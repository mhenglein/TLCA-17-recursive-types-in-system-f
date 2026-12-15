# Check both sides of the open law

This checks the two terms in [Algebra.Law](../../../formal/FrontierResearch/Algebra/Law.lean#L17-L20) for Z, including weakening of an arbitrary ambient context. Adapted from the [reader case](../../../formal/FrontierResearch/Algebra/Typing.lean#L67-L94).

````lean
import OpenTarget
namespace TLCA17.Open
open F17 Tm Algebra
open F17.CarrierAmplification.Continuation F17.FiniteSpecialisation.Relative

/-- The source specialization really is typed in the required open
    context, even with arbitrary extra hypotheses. -/
def context (s : Ty) (Γ : List Ty) :=
  let u := s.liftAt 0
  Z u :: alg u a :: Γ.map (Ty.liftAt 0)

theorem underTwo {n Γ m t} (h : Has n Γ m t) (s : Ty) :
    Has (n+1) (context s Γ) (under m) (t.liftAt 0) := by
  let u := s.liftAt 0
  have one : Has (n+1) (alg u a :: Γ.map (Ty.liftAt 0))
      ((m.liftTy 0).liftAt 0) (t.liftAt 0) :=
    weaken (freshType h 0) (by intro i v hi; simpa using hi)
  exact weaken one (by intro i v hi; simpa [context,u] using hi)

theorem bothTyped {n Γ s c r} (o : Ty.ok n s)
    (hc : Has n Γ c (.arr (Z s) s)) (hr : Has n Γ r (Interaction.recursion s (Z a))) :
    let u := s.liftAt 0
    Has (n+1) (context s Γ) (app (foldAt r) (app (under c) (var 0))) a ∧
    Has (n+1) (context s Γ)
      (app (app (app (inst (var 1) u) (inst ident u)) (foldAt r)) (var 0)) a := by
  let u := s.liftAt 0
  let Δ := context s Γ
  have q : Has (n+1) Δ (under r) (Interaction.recursion u (Z a)) := by
    simpa [Δ,u,Interaction.recursion,Z,a,Ty.liftAt,lift_lift s (Nat.le_refl 0),
      lift_lift (s.liftAt 0) (Nat.zero_le 1)] using underTwo hr s
  have d : Has (n+1) Δ (under c) (.arr (Z u) u) := by
    simpa [Δ,u,Z,a,Ty.liftAt,lift_lift s (Nat.le_refl 0)] using underTwo hc s
  have b : Has (n+1) Δ (inst (under r) a) (.arr (alg u a) (.arr u a)) := by
    simpa [alg,Z,a,Ty.put,Ty.liftAt,lift_lift u (Nat.le_refl 0)]
      using Has.inst q (show a.ok (n+1) from Nat.zero_lt_succ n)
  have f : Has (n+1) Δ (foldAt r) (.arr u a) := .app b (.var rfl)
  have g : Has (n+1) Δ (var 1) (alg u a) := .var rfl
  have ok := Ty.up o 0
  have b' : Has (n+1) Δ ident (.all (.arr (.var 0) (.var 0))) :=
    .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  have i : Has (n+1) Δ (inst ident u) (.arr u u) := Has.inst b' ok
  have x : Has (n+1) Δ (var 0) (Z u) := .var rfl
  have step := Has.inst g ok
  simp [Ty.put,Ty.liftAt,a,Z] at step
  exact ⟨.app f (.app d x),.app (.app (.app step i) f) x⟩

end TLCA17.Open
````
