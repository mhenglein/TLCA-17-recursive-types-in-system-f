import FrontierResearch.MIterator.Example
import FrontierResearch.Tower.Branch

/-! The standard Mendler iterator at a one-variable expression.
The parameter f has no free answer variable. -/
namespace F17.Hidden
open Tm F17.Stream

abbrev M := MIterator.carrier
def arg (f : Ty) := Ty.put 0 (M f) f
def step (f : Ty) := Ty.all (.arr (.arr (.var 0) (.var 1)) (.arr f (.var 1)))
def recFn (f : Ty) := lam (M f) (app (inst (var 0) (.var 0)) (var 1))
def wrap (f : Ty) := lam (arg f) (gen (lam (step f)
  (app (app (inst (var 0) (M f)) (recFn f)) (var 1))))
def iter (f) := gen (lam (step f) (recFn f))
def use (f) := app (inst (iter f) (.var 0)) (var 1)

theorem specify {f a : Ty} {k : Nat} (v : f.ok (k+1)) (u : a.ok 0) :
    (Ty.put k a f).ok k := by
  induction f generalizing k with
  | var i =>
    have g (n) : a.ok n := by
      induction n with
      | zero => exact u
      | succ _ ih => exact larger ih
    change i < k+1 at v
    by_cases h : i < k
    · simp [Ty.put,h,Ty.ok]
    · have e : i = k := by omega
      simp [Ty.put,e,g]
  | arr _ _ p q => exact ⟨p v.1,q v.2⟩
  | all b ih =>
    simp only [Ty.put,liftClosed u]
    exact ih v

variable {f : Ty} (v : f.ok 1)
include v

theorem stepOk : (step f).ok 1 :=
  ⟨⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,larger v,Nat.lt_succ_self _⟩
theorem good : (M f).ok 0 := ⟨stepOk v,Nat.zero_lt_succ _⟩
theorem argOk : (arg f).ok 0 := specify v (good v)

theorem callTyped (Γ) : Has 1 (step f :: Γ) (recFn f) (.arr (M f) (.var 0)) := by
  have r : Has 1 [M f,step f] (var 0) (M f) := .var rfl
  have h := Has.inst (r.append Γ) (show Ty.ok 1 (.var 0) from Nat.zero_lt_succ _)
  simp only [MIterator.body,MIterator.step,MIterator.stepBody,Ty.put,putClosed v,
    Ty.liftAt] at h
  exact .lam (larger (good v)) (.app h (.var rfl))

theorem wrapHas : Has 0 [] (wrap f) (.arr (arg f) (M f)) := by
  have k : Has 1 [step f,arg f] (var 0) (step f) := .var rfl
  apply Has.lam (argOk v)
  apply Has.gen
  simp only [List.map,liftClosed (argOk v)]
  exact .lam (stepOk v) (.app (.app (.inst k (larger (good v))) (callTyped v _)) (.var rfl))

theorem iterHas : Has 0 [] (iter f) (.all (.arr (step f) (.arr (M f) (.var 0)))) :=
  .gen (.lam (stepOk v) (callTyped v []))

theorem sides :
    Has 1 [arg f,step f] (app (use f) (app (wrap f) (var 0))) (.var 0) ∧
    Has 1 [arg f,step f] (app (app (inst (var 1) (M f)) (use f)) (var 0)) (.var 0) := by
  have k : Has 1 [arg f,step f] (var 1) (step f) := .var rfl
  have r := Has.inst ((more (iterHas v)).append [arg f,step f])
    (show Ty.ok 1 (.var 0) from Nat.zero_lt_succ _)
  simp [Ty.put,step,Ty.liftAt,putClosed v,putClosed (good v)] at r
  have a : Has 1 [arg f,step f] (use f) (.arr (M f) (.var 0)) := .app r k
  exact ⟨.app a (.app ((more (wrapHas v)).append _) (.var rfl)),
    .app (.app (.inst k (larger (good v))) a) (.var rfl)⟩

theorem computation :
    Conv (app (use f) (app (wrap f) (var 0)))
      (app (app (inst (var 1) (M f)) (use f)) (var 0)) := by
  have r : Conv (use f) (lam (M f) (app (inst (var 0) (.var 0)) (var 2))) := by
    apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
    apply Conv.trans (Conv.beta _ _ _)
    simp [recFn,Tm.putTy,Tm.put,Tm.liftAt,Ty.put,putClosed (good v)]
    exact .refl
  apply Conv.trans (.app r (.beta _ _ _))
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (.app (.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.liftAt,Tm.liftTy,Tm.putTy,Ty.put,putClosed (good v),recFn]
  exact .app (.app .refl r.symm) .refl

end F17.Hidden
