import FrontierResearch.Interaction.Observe

/-! Both maps commute with the algebra on an arbitrary input.
Their common equation does not determine a unique term. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott F17.Tower F17.Tower.Option

def hom (m n b c f) :=
  Has 0 [] f (.arr m n) ∧
  Conv (app f (app b (var 0))) (app c (app (lift mapG m n f) (var 0)))

def endomorphism (n c f) := hom n n c c f

theorem idEndo {n} (u : Ty.ok 0 n) (c) : endomorphism n c (unitFn n) :=
  ⟨idHas u,(Conv.beta n (var 0) _).trans (.app .refl (identity u _).symm)⟩

variable {n c r} (v : Rule n c r)
include v

theorem reduceAt :
    Conv (app (inst (returnAt n (observe n r)) n) (algebra n c))
      (app (app (inst (algebra n c) n) (round n c r)) (var 0)) := by
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [putTy,put,Ty.put,putClosed v.good,(typeFree (obsHas v)).2,
    subst (obsHas v),still (algHas v.good v.code)]
  apply Conv.app _ .refl
  apply Conv.app .refl
  apply Conv.lam
  exact (readAt v.good v.code _).symm

theorem commutes : endomorphism n c (round n c r) := by
  refine ⟨roundHas v,?_⟩
  apply Conv.trans (compApply (readHas v.good v.code).bound (obsHas v).bound _)
  apply Conv.trans (Conv.app .refl (obsAt v))
  apply Conv.trans (readAt v.good v.code _)
  exact (reduceAt v).trans (applyAlg v.good v.code _ _)

theorem failsAt (i) :
    let x := power (succ n c) i (var 0)
    Has 0 [n] x n ∧ ¬ Conv (app (round n c r) x) x := by
  have t := powerHas (succHas (split v)) (Has.var (i := 0) (a := n) (Γ := [n]) rfl) i
  refine ⟨t,fun e => fail v (.app ((obsHas v).append [n]) t) i ?_⟩
  exact (compApply (readHas v.good v.code).bound (obsHas v).bound _).symm.trans e

theorem different : ¬ Conv (round n c r) (unitFn n) := fun e =>
  (failsAt v 0).2 ((Conv.app e .refl).trans (Conv.beta n (var 0) _))

end F17.Interaction
