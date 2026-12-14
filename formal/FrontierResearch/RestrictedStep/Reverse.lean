import FrontierResearch.RestrictedStep.Interface

namespace F17.RestrictedStep
open Tm
open SelectedAnswers (Y)

/-- A reverse argument d : Z → X removes the obstruction.
    Under the binders z,d,i,f, use f (d z). -/
def send := gen (lam (.arr (.var 1) (.var 0)) (lam (.arr (.var 0) (.var 1))
  (lam (.var 0) (app (var 3) (app (var 1) (var 0))))))

def firstType (u : Ty) := Ty.arr (.var 0) (u.liftAt 0)
def restore (u : Ty) (k : Tm) :=
  gen (lam (firstType u) (app (inst ((k.liftTy 0).liftAt 0) (.var 0)) send))

theorem sendType (u : Ty) (n Γ) :
    Has (n+1) (firstType u :: Γ) send (request (u.liftAt 0) .both) := by
  have a : Ty.ok (n+2) (.var 1) := Nat.succ_lt_succ (Nat.zero_lt_succ _)
  have b : Ty.ok (n+2) (.var 0) := Nat.zero_lt_succ _
  exact .gen (.lam ⟨a,b⟩ (.lam ⟨b,a⟩ (.lam b
    (.app (a := .var 1) (.var rfl) (.app (a := .var 0) (.var rfl) (.var rfl))))))

theorem restoreTyped {n u k Γ} (hu : Ty.ok (n+1) u)
    (hk : Has (n+1) Γ k (access u .both)) :
    Has (n+1) Γ (restore u k) (RAlg u Y) := by
  have f := Algebra.freshType hk 0
  have a := SelectedAnswers.shift f 0 (firstType u :: Γ.map (Ty.liftAt 0))
    (fun _ _ h => h)
  have x := Has.inst a (a := .var 0) (Nat.zero_lt_succ _)
  have swap : ((u.liftAt 0).liftAt 0).liftAt (0+1+1) =
      ((u.liftAt 0).liftAt 0).liftAt (0+1) := by
    rw [← Algebra.lift_lift (u.liftAt 0) (Nat.zero_le 1),← Ty.liftLift u 0,
      ← Ty.liftLift (u.liftAt 0) 0]
  simp only [request,rest,Ty.liftAt,Ty.put,swap,Ty.cancel] at x
  exact .gen (.lam ⟨Nat.zero_lt_succ _,Ty.up hu 0⟩ (.app x (sendType u _ _)))

theorem restored (u : Ty) : Conv (restore u (view u .both)) (var 0) := by
  refine Conv.trans (.gen (.lam (firstType u) ?_))
    (.trans (.gen (.eta (firstType u) (inst (var 0) (.var 0)))) (.etaTy (var 0)))
  change Conv (app (inst (gen _) (.var 0)) send) _
  refine Conv.trans (.app (.betaTy _ _) .refl) ?_
  refine Conv.trans (.beta _ _ send) ?_
  change Conv (app (inst (var 1) (.var 0)) (app (app (inst send (.var 0)) idX) idX))
    (app (inst (var 1) (.var 0)) (var 0))
  exact .app .refl ((FiniteSpecialisation.Check.norm 8 _).property.trans
    (.eta (.var 0) (var 0)))

end F17.RestrictedStep
