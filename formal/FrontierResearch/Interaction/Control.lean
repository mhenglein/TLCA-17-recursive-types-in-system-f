import FrontierResearch.Interaction.Data

/-! The reader does return every numeral. A strict constructor can
have a left inverse, yet cannot have the full recursor. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott F17.Tower F17.Tower.Option

def C := Hidden.wrap Hidden.g

theorem typedC : Has 0 [] C (.arr (G M) M) := Hidden.wrapHas Hidden.gOk

theorem onShape {n c} (u : Ty.ok 0 n) (p : Has 0 [] c (.arr (G n) n)) :
    hom M n C c (read n c) := by
  refine ⟨readHas u p,?_⟩
  apply Conv.trans (readAt u p _)
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans _ (applyAlg u p (read n c) _)
  simp [Hidden.recFn,putTy,put,Ty.put,putClosed okM,liftAt,liftTy,still (algHas u p)]
  exact .refl

theorem generated {n c} (u : Ty.ok 0 n) (p : Has 0 [] c (.arr (G n) n)) (i) :
    let x := power (succ M C) i (zero M C)
    Has 0 [] x M ∧ Conv (app (read n c) x) (power (succ n c) i (zero n c)) :=
  numeral okM u typedC p (onShape u p) i

/-- The step in the suggested packing term k[N] id x needs a function
into A. Its identity would require the closed type N to be A. -/
theorem wrongId {n} (u : Ty.ok 0 n) (Γ) :
    ¬ Has 1 Γ (unitFn n) (.arr n (.var 0)) := by
  intro h
  cases h with
  | lam _ b =>
    cases b with
    | var e =>
      simp at e
      subst n
      exact Nat.lt_irrefl 0 u

open Pure.Model
open Tags (ap bot cb)

theorem strictSplit :
    Has 0 [] ident I ∧ Embeds 0 I I (unitFn I) (unitFn I) ∧
    ∀ r, Has 0 [] r (recursion I I) → ¬ Algebra.Law I (unitFn I) r := by
  have u := Example.okI
  have h := idHas u
  refine ⟨ii,⟨u,u,h,h,(Conv.beta I (var 0) _).trans (Conv.beta I (var 0) _)⟩,?_⟩
  intro r p law
  exact live p law (Tags.eval Tags.Boundary.finId cb)

theorem inhabited :
    (∀ i, let x := power (succ M C) i (zero M C)
          Has 0 [] x M ∧ Conv (app (read M C) x) x) ∧
    ¬ LeftInv (unitFn M) (read M C) ∧
    ¬ LeftInv (read M C) (unitFn M) := by
  have a := noBack okM typedC (idHas okM)
  refine ⟨generated okM typedC,a,fun k => a ?_⟩
  apply Conv.trans (Conv.beta M (var 0) _)
  exact (Conv.app .refl (Conv.beta M (var 0) (var 0)).symm).trans k

end F17.Interaction
