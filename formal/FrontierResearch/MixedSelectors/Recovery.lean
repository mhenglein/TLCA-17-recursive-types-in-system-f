import FrontierResearch.MixedSelectors.Tags

/-! The common part of a partial tag suffices to recover every token.
The induction changes coordinates at every visit to a restricted tag. -/
namespace F17.MixedSelectors
open Pure.Model Diagonal
open Height (sub)
open Tags (bot cb ap closedAp)
open ProperSubtree.Interval (high)
open SelectorUnions (limit Increasing)

theorem ground (n s) : Ground (cut n s) := by
  induction n generalizing s with
  | zero => exact fun _ _ v => v
  | succ n ih =>
    intro f p v
    right
    exact ⟨arrowsGround (ih .one) s (closedAp p _) (high p v _),
      arrowsGround (ih .two) s (closedAp p _) (high p v _)⟩

theorem nextCut (n s) : Grows (cut n s) (cut (n+1) s) := by
  induction n generalizing s with
  | zero => exact fun _ p a z => closedCut 1 s p (Square.greatest a) (ground 1 s p z)
  | succ n ih =>
    intro f p a z
    exact growsMix (s := s) (t := hull (dom a)) ih (finCut (n+1))
      (closedAp p (hull (dom a))) (cod a) z

theorem increasing (s) {f} (p : Closed f) : Increasing (fun n => cut n s f) := by
  intro i j e
  induction e with
  | refl => exact sub.refl _
  | step _ ih => exact ih.trans (nextCut _ s p)

theorem recover (n s) : Recovers n (cut n s) := by
  induction n generalizing s with
  | zero =>
    intro f _ a k
    cases a <;> simp at k
  | succ n ih =>
    intro f p a k v
    cases a with
    | ground => exact ground _ s p v
    | arr us b =>
      simp only [Tok.arr.sizeOf_spec] at k
      have m : sizeOf b ≤ n := by omega
      have z : ap f (hull us) b := ⟨us,v,fun _ e => member e⟩
      right
      exact ⟨arrowsRecovers (ih .one) s (closedAp p _) b m z,
        arrowsRecovers (ih .two) s (closedAp p _) b m z⟩

theorem recoverLimit (s) {f} (p : Closed f) : limit (fun n => cut n s f) = f := by
  funext a
  apply propext
  refine ⟨?_,fun v => ⟨sizeOf a,recover _ s p a (Nat.le_refl _) v⟩⟩
  rintro ⟨n,v⟩
  exact smaller n s p a v

theorem closedAct (s) {f} (p : Closed f) (t x y) : Closed (act s f t x y) := by
  cases s
  · exact closedAp (closedAp p _) _
  · exact closedAp (closedAp (closedAp p _) _) _

theorem low {s f} (p : Closed f) (m : ordinary s f) : cut 0 s f = bot := by
  have b : act s f vv bot bot = bot := by
    simpa using m vv validVV atO bot bot cb cb
  have z : ¬ f Tok.ground := by
    intro v
    have w : act s f vv bot bot .ground := by
      cases s
      · exact high (closedAp p _) (high p v _) _
      · exact high (closedAp (closedAp p _) _) (high (closedAp p _) (high p v _) _) _
    rw [b] at w
    exact w
  funext a
  exact propext ⟨fun y => False.elim (z y),fun y => False.elim y⟩

/-- The arguments and the output all use the *tested* slot j.
The *outer* slot s controls only whether one or two arguments are used. -/
theorem approximation (n) {s f} (h : Closed f) (u : U s f) : L s (cut n s f) := by
  induction n generalizing s f with
  | zero => rw [low h (bounds.up _ _ u).1]; exact (bounds.complete s).base
  | succ n ih =>
    apply bounds.down
    constructor
    · intro t o e x y v w
      rw [elsewhere n s h e]
      exact (bounds.up _ _ u).1 t o e x y v w
    intro j x y v w a b
    rw [atSlot n s j f v w]
    exact ih (closedAct s h _ _ _) ((bounds.up _ _ u).2 j _ _
      (closedCut n j v) (closedCut n j w) (ih v a) (ih w b))

theorem coincide (s) {f} (h : Closed f) : U s f ↔ L s f := by
  refine ⟨fun u => ?_,inside s f⟩
  have m := (bounds.complete s).chain _ (increasing s h) (fun n => approximation n h u)
  rwa [recoverLimit s h] at m

theorem fixedPoint (s f) : L s f ↔ F L L s f := by
  refine ⟨fun y => variance inside (same L) s f (lower improved _ _ y),fun y => ?_⟩
  exact bounds.down _ _ ⟨y.1,fun j x z h k u v =>
    y.2 j x z h k ((coincide j h).mp u) ((coincide j k).mp v)⟩

end F17.MixedSelectors
