import FrontierResearch.FiniteSelectors.Tags
import FrontierResearch.FiniteSelectors.Bounds

/-! Recovery uses the common branch at every arity. The base of
approximation uses a fresh tag even if the zero-argument tag is in J. -/
namespace F17.FiniteSelectors
open Pure.Model Diagonal
open Height (sub)
open Tags (bot cb ap closedAp)
open ProperSubtree.Interval (high)
open MixedSelectors (Ground Grows Recovers)
open SelectorUnions (limit Increasing)

theorem ground (J n s) : Ground (cut J n s) := by
  induction n generalizing s with
  | zero => exact fun _ _ v => v
  | succ n ih =>
    intro f p v
    right
    exact ⟨high p v _,fun j _ => arrowsGround (ih j) s (closedAp p _) (high p v _)⟩

theorem nextCut (J n s) : Grows (cut J n s) (cut J (n+1) s) := by
  induction n generalizing s with
  | zero => exact fun _ p a z => closedCut J 1 s p (Square.greatest a) (ground J 1 s p z)
  | succ n ih =>
    intro f p a z
    exact growsMix (J := J) (s := s) (t := hull (dom a)) ih (finCut J (n+1))
      (closedAp p (hull (dom a))) (cod a) z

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
      have z : ap f (hull us) b := ⟨us,v,fun _ e => member e⟩
      right
      exact ⟨z,fun j _ => arrowsRecovers (ih j) s (closedAp p _) b m z⟩

theorem recoverLimit (J s) {f} (p : Closed f) : limit (fun n => cut J n s f) = f := by
  funext a
  apply propext
  refine ⟨?_,fun v => ⟨sizeOf a,recover J _ s p a (Nat.le_refl _) v⟩⟩
  rintro ⟨n,v⟩
  exact smaller J n s p a v

theorem runGround {f} (p : Closed f) (v : f .ground) (xs) : run f xs .ground := by
  induction xs generalizing f with
  | nil => exact v
  | cons x xs ih => exact ih (closedAp p _) (high p v _)

theorem low {J s f} (p : Closed f) (m : ordinary J s f) : cut J 0 s f = bot := by
  obtain ⟨t,o,_,d⟩ := fresh J vv
  have c : inputs Closed (List.replicate s bot) := by
    intro x h
    rw [(List.mem_replicate.mp h).2]
    exact cb
  have b : act f t (List.replicate s bot) = bot := by
    rcases List.mem_cons.mp (m t o d _ (List.length_replicate ..) c) with k|k
    · exact k
    exact (List.mem_replicate.mp k).2
  have z : ¬ f Tok.ground := by
    intro v
    have w : act f t (List.replicate s bot) .ground :=
      runGround (closedAp p _) (high p v _) _
    rw [b] at w
    exact w
  funext a
  exact propext ⟨fun y => False.elim (z y),fun y => False.elim y⟩

theorem approximation {J} (n) {s f} (h : Closed f) (u : U J s f) : L J s (cut J n s f) := by
  induction n generalizing s f with
  | zero =>
    rw [low h ((bounds J).up _ _ u).1]
    exact ((bounds J).complete s).base
  | succ n ih =>
    apply (bounds J).down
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
  exact (bounds J).down _ _ ⟨y.1,fun j m xs l c a => y.2 j m xs l c
    (fun x p => (coincide J j (c x p)).mp (a x p))⟩

end F17.FiniteSelectors
