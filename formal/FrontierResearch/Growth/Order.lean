import FrontierResearch.Growth.Peak

/-! The comparison in one coordinate is independent of the policy. -/
namespace F17.Growth
open Pure.Model
open Tags (ap bot closedAp eval)
open Rows (Below apBelow same)

theorem applications {f g} (u : Closed f) (v : Closed g)
    (p : ∀ x, Closed x → Below (ap f x) (ap g x)) : Below f g := by
  intro a h
  have k := p _ (closedHull (dom a)) (cod a)
  exact (etaSem v a).mp (k ((etaSem u a).mpr h))

theorem strict {p i f} (u : Closed f) (h : ∀ t, ¬ look p (some i) f t) :
    Below f (peak p (some i)) := by
  induction p generalizing f with
  | atom => exact fun t a => False.elim (h t a)
  | fn s t a b =>
    apply applications u (peakGood _ _)
    intro x c y r
    change ap (Tags.absD (fun z => union
      (constant t (extend (some i) (look s (some i) z))) (peak t (some i)))) x y
    rw [eval (peakFin s t (some i)) c]
    by_cases e : ∃ z, look s (some i) x z
    · left
      have m (p : Form) (v : Tok) : constant p (extend (some i) (look s (some i) x)) v := by
        induction p generalizing v with
        | atom => exact e
        | fn _ _ _ ih => exact ih (cod v)
      exact m _ _
    · right
      exact b (closedAp u _) h _ (apBelow (same f) (a c (fun z w => e ⟨z,w⟩)) y r)

theorem fromArg {n s t f x} (c : good x)
    (a : limited n (extract s x)) (b : limited n (extract (.fn s t) f)) :
    limited n (extract t (act f x)) := by
  intro i e u h
  have p := strict (c (some i)) (show ∀ y, ¬ look s (some i) _ y from a i e)
  exact b i e u ((lookFin t (some i) Tags.Boundary.finId).mono
    (apBelow (same (f (some i))) p) h)

end F17.Growth
