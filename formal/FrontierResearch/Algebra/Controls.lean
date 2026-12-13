import FrontierResearch.Algebra.Collect

namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Tm

/-- At T = ∀B.B, the empty type can be eliminated at the result variable.
This term witnesses the recursor type. It ignores the step entirely. -/
def trivialR :=
  gen (lam (RAlg (voidType.liftAt 0) (.var 0))
    (lam voidType (inst (var 0) (.var 0))))

theorem control :
    Has 0 [] (readAt voidType) (.arr (P voidType) voidType) ∧
    Has 0 [] trivialR (RType voidType) ∧
    uses [unitTest] 0 (readAt voidType) ∧ uses [unitTest] 0 trivialR ∧
    ¬ Law voidType (readAt voidType) trivialR := by
  have a : voidType.ok 0 := Nat.zero_lt_succ _
  have q := Instances.reverse a
  have t : Has 0 [] trivialR (RType voidType) := by
    apply Has.gen
    apply Has.lam
    · simp [RAlg,P,voidType,Ty.ok,Ty.liftAt]
    apply Has.lam
    · exact Nat.zero_lt_succ _
    · exact Has.inst (b := .var 0) (a := .var 0) (.var rfl) (Nat.zero_lt_succ _)
  have u : uses [unitTest] 0 trivialR := ⟨trivial,Or.inl ⟨0,rfl⟩⟩
  exact ⟨q.1.decode,t,q.2.2,u,exclude q.1.decode t q.2.2 u⟩

end F17.Algebra
