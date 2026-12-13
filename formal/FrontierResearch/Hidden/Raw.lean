import FrontierResearch.Hidden.Iterator

/-! A raw inverse and a raw recursor. Neither conversion implies that the
programs have the required types. -/
namespace F17.Hidden
open Tm F17.Stream

def project (f : Ty) := lam (M f) (app (inst (var 0) (arg f))
  (gen (lam (.arr (.var 0) (arg f)) (lam f (var 0)))))

theorem rawInverse (f) : LeftInv (project f) (wrap f) := by
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,Tm.liftAt,Tm.liftTy,recFn]
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  exact Conv.beta _ _ _

/-- In the free context [p,g], write the attempted step at X as
λr p. g[X] (λx:X.x) r p. The identity must have type X → M. -/
def tryStep (f : Ty) := gen (lam (.arr (.var 0) (.var 1)) (lam f
  (app (app (app (inst (var 3) (.var 0)) (Tower.unitFn (.var 0))) (var 1)) (var 0))))
def tryRec (f : Ty) := lam (M f)
  (app (inst (var 0) (.var 0)) ((tryStep f).liftAt 0))

theorem rawLaw {f} (v : Ty.ok 1 f) :
    Conv (app (tryRec f) (app (wrap f) (var 0)))
      (app (app (app (inst (var 1) (M f)) (Tower.unitFn (M f))) (tryRec f)) (var 0)) := by
  apply Conv.trans (Conv.beta _ _ _)
  simp only [Tm.put,Packing.dropTm]
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [recFn,Tm.put,Tm.liftAt,Tm.putTy,Tm.liftTy,Ty.put,putClosed (good v)]
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [tryRec,tryStep,Tower.unitFn,Tm.put,Tm.liftAt,Tm.putTy,Ty.put]
  exact .refl

theorem invalid {n Γ f} :
    ¬ Has n Γ (Tower.unitFn (.var 0)) (.arr (.var 0) (M f)) := by
  intro h
  cases h with
  | lam _ hb =>
    cases hb with
    | var e => simp [M,MIterator.carrier] at e

end F17.Hidden
