import FrontierResearch.Diagonal.Transfer

/-! A proper compound pattern can replace only a closed subtree.
This test does not have to inspect either program. -/
namespace F17.Diagonal
open Interaction (recursion)

def bare : Ty → Prop
  | .var _ => True
  | .arr a b => (¬ a.ok 0 ∧ bare a) ∧ (¬ b.ok 0 ∧ bare b)
  | .all b => ¬ b.ok 0 ∧ bare b

theorem noHole {τ} (h : legal τ) (a d) (p : ¬ (fill τ a d).ok 0 ∧ bare (fill τ a d)) :
    a = fill τ a d := by
  induction a generalizing d with
  | var i =>
    by_cases v : i < d
    · simp [fill,v]
    · exact False.elim (p.1 (by rw [fill,if_neg v]; exact h _))
  | arr a b u v =>
    exact congr (congrArg Ty.arr (u _ p.2.1)) (v _ p.2.2)
  | all b u => exact congrArg Ty.all (u _ p.2)

theorem unique {n} (u : bare n) : rigid n := by
  rintro a ⟨z,τ,h,rfl⟩
  cases a with
  | var i => exact False.elim (z ⟨i,rfl⟩)
  | arr a b =>
    exact congr (congrArg Ty.arr (noHole h a _ u.1)) (noHole h b _ u.2)
  | all b => exact congrArg Ty.all (noHole h b _ u)

theorem noRule {n c r a f} (o : n.ok 0) (b : bare n) (k : check true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) :
    ¬ Algebra.Law n c r := fun h => (restricted o p v h (unique b)).2 k

/-- The same result holds for any convertible choice of constructor
and recursor with their types preserved. -/
theorem replace {n c r a f c' r'} (o : Ty.ok 0 n)
    (p : Has 0 [] c' (.arr a n)) (v : Has 0 [] r' (recursion n f))
    (eq : Algebra.Law n c r) (e : Conv c c') (g : Conv r r') :
    atSite n false c' ∨ atSite n true r' := by
  by_cases h : atSite n false c'
  · exact .inl h
  right
  apply Classical.byContradiction
  intro q
  have ok := accepted o p h
  have step := available ok (passes o (distinct p) (fun _ => ok) v q)
  have s : start n c = start n c' :=
    congrArg (fun x => Tags.ap x Tags.bot) (sound e (valid (base n)) Stream.Raw.valid)
  have t : raw n r = raw n r' := sound g (valid _) Stream.Raw.valid
  have bad := loops o eq
  unfold call at bad
  rw [s,t] at bad
  exact noFix step bad

end F17.Diagonal
