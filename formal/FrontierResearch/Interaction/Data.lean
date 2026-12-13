import FrontierResearch.Interaction.Commute

/-! Every algebra endomorphism fixes all numerals, by conversion. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott F17.Tower F17.Tower.Option

theorem liftedZero {m n f} (u : Ty.ok 0 m) (v : Ty.ok 0 n) (e : Has 0 [] f (.arr m n)) :
    Conv (app (lift mapG m n f) (inZero m)) (inZero n) := by
  apply Conv.trans (image u v e _)
  rw [(typeFree (zeroTyped u)).1,still (zeroTyped u),still (zeroTyped u)]
  exact .gen (.lam _ (.lam _ (onZero _ _ _ _)))

theorem liftedSucc {m n f} (u : Ty.ok 0 m) (v : Ty.ok 0 n) (e : Has 0 [] f (.arr m n)) :
    Conv (app (lift mapG m n f) (app (inSucc m) (var 0)))
      (app (inSucc n) (app f (var 0))) := by
  apply Conv.trans (image u v e _)
  apply Conv.trans _ (Conv.beta _ _ _).symm
  simp [Tm.liftTy,Tm.liftAt,put,(typeFree (succTyped u)).1,still (succTyped u),
    (typeFree e).1,still e]
  apply Conv.gen
  apply Conv.lam
  apply Conv.lam
  apply Conv.trans (onSucc _ _ _ _ _)
  apply Conv.trans (Conv.beta _ _ _)
  simp [put,subst e]
  exact .refl

variable {m n b c f} (u : Ty.ok 0 m) (v : Ty.ok 0 n)
  (t : Has 0 [] b (.arr (G m) m)) (p : Has 0 [] c (.arr (G n) n)) (e : hom m n b c f)
include u v t p e

theorem lawAt (x) :
    Conv (app f (app b x)) (app c (app (lift mapG m n f) x)) := by
  have w := Conv.replace e.2 (G m) x
  have l : Has 0 [] (lift mapG m n f) (.arr (G m) (G n)) := .app (typed u v) e.1
  simpa [put,subst t,subst p,subst e.1,subst l] using w

theorem startAt : Conv (app f (zero m b)) (zero n c) :=
  (lawAt u v t p e _).trans (.app .refl (liftedZero u v e.1))

theorem nextAt (x) : Conv (app f (app (succ m b) x)) (app (succ n c) (app f x)) := by
  apply Conv.trans (Conv.app .refl (compApply t.bound (succTyped u).bound x))
  apply Conv.trans (lawAt u v t p e _)
  apply Conv.trans _ (compApply p.bound (succTyped v).bound _).symm
  apply Conv.app .refl
  have l : Has 0 [] (lift mapG m n f) (.arr (G m) (G n)) := .app (typed u v) e.1
  simpa [put,subst e.1,subst (succTyped u),subst (succTyped v),subst l] using
    Conv.replace (liftedSucc u v e.1) m x

theorem numeral (i) :
    let x := power (succ m b) i (zero m b)
    Has 0 [] x m ∧ Conv (app f x) (power (succ n c) i (zero n c)) := by
  refine ⟨powerHas (compTyped u t (succTyped u)) (.app t (zeroTyped u)) i,?_⟩
  induction i with
  | zero => exact startAt u v t p e
  | succ i ih => exact (nextAt u v t p e _).trans (.app .refl ih)

end F17.Interaction
