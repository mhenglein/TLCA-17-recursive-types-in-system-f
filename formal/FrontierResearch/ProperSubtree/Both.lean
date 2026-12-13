import FrontierResearch.ProperSubtree.Exact

/-! O = ∀Z.Z observes the least allowed predicate at its own tag.
Keeping only that predicate works at either polarity, including both. -/
namespace F17.ProperSubtree.Both
open Pure.Model Diagonal
open Tags (initial extendAt)
open Interaction (recursion)

abbrev scope := Exact.scope vv

def Q := greatest [vv] vv

abbrev policy := Exact.policy vv Q

theorem uniqueAt : policy vv Q := fun _ _ => Iff.rfl

theorem outside {t} (v : t ≠ vv) (q) : policy t q := fun e => False.elim (v e)

theorem original (x) : Q.holds x ↔ holds policy vv initial x := by
  have pos : ∀ t ∈ [vv], positive true t := by simp [vv,positive]
  have b := equilibrium pos
  have h : Q.holds x ↔ holds (baseline [vv]) vv initial x :=
    ⟨b.1 vv (by simp) x,b.2 vv (by simp) x⟩
  rw [h]
  constructor
  · intro z i o q u
    apply z i o q
    intro m y g
    have e : i = vv := by simpa using m
    subst i
    exact (u rfl y).mpr g
  intro z i o q u
  by_cases e : i = vv
  · subst i
    exact u (by simp) _ (z vv o Q uniqueAt)
  exact z i o q (outside e q)

theorem solution : Exact.Solution vv Q :=
  ⟨validVV,by simp [bare,vv,Ty.ok],by simp [vv,check],by simp [vv,check,safe],original⟩

/-- Every closed strict subtree is O. No polarity condition on these occurrences. -/
theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n) (z : covers scope true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r :=
  Exact.noRule solution o g z p v

end F17.ProperSubtree.Both
