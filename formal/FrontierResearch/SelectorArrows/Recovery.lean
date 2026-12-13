import FrontierResearch.SelectorArrows.Tags
import FrontierResearch.SelectorArrows.Bounds

/-! Recovery uses the common branch at every arity. The base of
approximation uses a fresh tag even if the zero-argument tag is in J. -/
namespace F17.SelectorArrows
open Pure.Model Diagonal
open Height (sub)
open Tags (bot cb ap closedAp)
open ProperSubtree.Interval (high)
open MixedSelectors (Ground Grows Recovers wrapGround wrapGrows)
open FiniteSelectors (arrowsGround arrowsRecovers inputs act runGround closedRun)
open SelectorUnions (limit Increasing)

theorem ground (J n i) : Ground (cut J n i) := by
  induction n generalizing i with
  | zero => exact fun _ _ v => v
  | succ n ih =>
    cases i with
    | atom s =>
      intro f p v
      right
      exact ⟨high p v _,fun j _ => arrowsGround (ih j) s (closedAp p _) (high p v _)⟩
    | arr _ b => exact wrapGround (ih b)

theorem nextCut (J n i) : Grows (cut J n i) (cut J (n+1) i) := by
  induction n generalizing i with
  | zero => exact fun _ p a z => closedCut J 1 i p (Square.greatest a) (ground J 1 i p z)
  | succ n ih =>
    cases i with
    | atom s =>
      intro f p a z
      exact growsMix (J := J) (s := s) (t := hull (dom a)) ih (finCut J (n+1))
        (closedAp p (hull (dom a))) (cod a) z
    | arr a b => exact wrapGrows (ih a) (ih b) (finCut J (n+1) b)

theorem increasing (J s) {f} (p : Closed f) : Increasing (fun n => cut J n s f) := by
  intro i j e
  induction e with
  | refl => exact sub.refl _
  | step _ ih => exact ih.trans (nextCut J _ s p)

theorem recover (J n s) : Recovers n (cut J n s) := by
  induction n generalizing s with
  | zero =>
    intro f _ a k
    cases a <;> simp at k
  | succ n ih =>
    intro f p a k v
    cases a with
    | ground => exact ground J _ s p v
    | arr us b =>
      simp only [Tok.arr.sizeOf_spec] at k
      have m : sizeOf b ≤ n := by omega
      cases s with
      | atom d =>
        have z : ap f (hull us) b := ⟨us,v,fun _ e => member e⟩
        right
        exact ⟨z,fun j _ => arrowsRecovers (ih j) d (closedAp p _) b m z⟩
      | arr i j =>
        apply ih j (closedAp p (cut J n i (hull us))) b m
        refine ⟨us,v,?_⟩
        intro x e
        have y : sizeOf x < sizeOf us := List.sizeOf_lt_of_mem e
        exact ih i (closedHull us) x (by omega) (member e)

theorem recoverLimit (J s) {f} (p : Closed f) : limit (fun n => cut J n s f) = f := by
  funext a
  apply propext
  refine ⟨?_,fun v => ⟨sizeOf a,recover J _ s p a (Nat.le_refl _) v⟩⟩
  rintro ⟨n,v⟩
  exact smaller J n s p a v

theorem noGround {J i f} (p : Closed f) (u : U J i f) : ¬ f Tok.ground := by
  induction i generalizing f with
  | arr a b _ ih =>
    have y := (bounds J).up _ _ u bot cb ((bounds J).complete a).base
    exact fun v => ih (closedAp p bot) y (high p v bot)
  | atom s =>
    have m := ((bounds J).up _ _ u).1
    obtain ⟨t,o,_,d⟩ := fresh J vv
    have c : inputs Closed (List.replicate s bot) := by
      intro x h
      rw [(List.mem_replicate.mp h).2]
      exact cb
    have b : act f t (List.replicate s bot) = bot := by
      rcases List.mem_cons.mp (m t o d _ (List.length_replicate ..) c) with k|k
      · exact k
      exact (List.mem_replicate.mp k).2
    intro v
    have w : act f t (List.replicate s bot) .ground :=
      runGround (closedAp p _) (high p v _) _
    rw [b] at w
    exact w

theorem low {J i f} (p : Closed f) (u : U J i f) : cut J 0 i f = bot := by
  funext a
  exact propext ⟨fun y => False.elim (noGround p u y),fun y => False.elim y⟩

theorem approximation {J} (n) {i f} (h : Closed f) (u : U J i f) : L J i (cut J n i f) := by
  induction n generalizing i f with
  | zero =>
    rw [low h u]
    exact ((bounds J).complete i).base
  | succ n ih =>
    apply (bounds J).down
    cases i with
    | arr a b =>
      intro x c k
      rw [atArrow J n a b f c]
      exact ih (closedAp h _) ((bounds J).up _ _ u _ (closedCut J n a c) (ih c k))
    | atom s =>
      constructor
      · intro t o e xs l c
        rw [elsewhere n s h e]
        exact ((bounds J).up _ _ u).1 t o e xs l c
      intro j m xs l c a
      rw [atSlot m n s f l c]
      apply ih (closedRun (closedAp h _) _)
      apply ((bounds J).up _ _ u).2 j m _ (by simpa only [List.length_map] using l)
      · intro y v
        obtain ⟨x,p,rfl⟩ := List.mem_map.mp v
        exact closedCut J n j (c x p)
      intro y v
      obtain ⟨x,p,rfl⟩ := List.mem_map.mp v
      exact ih (c x p) (a x p)

theorem coincide (J s) {f} (h : Closed f) : U J s f ↔ L J s f := by
  refine ⟨fun u => ?_,inside J s f⟩
  have m := ((bounds J).complete s).chain _ (increasing J s h) (fun n => approximation n h u)
  rwa [recoverLimit J s h] at m

theorem fixedPoint (J s f) : L J s f ↔ F J (L J) (L J) s f := by
  refine ⟨fun y => variance (inside J) (same _) s f (lower (improved J) _ _ y),fun y => ?_⟩
  apply (bounds J).down
  cases s with
  | atom =>
    exact ⟨y.1,fun j m xs l c a => y.2 j m xs l c
      (fun x p => (coincide J j (c x p)).mp (a x p))⟩
  | arr a b => exact fun x c v => y x c ((coincide J a c).mp v)

end F17.SelectorArrows
