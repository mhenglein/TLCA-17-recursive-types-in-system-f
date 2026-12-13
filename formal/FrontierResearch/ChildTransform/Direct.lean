import FrontierResearch.ChildTransform.Point
import FrontierResearch.PositiveEncoding.Relay

/-! The exact changed-call family. This module checks typing and the
zero computation. The restriction on the successor computation is the
ordinary argument in notes/child-transform.md. -/
namespace F17.ChildTransform
open Tm F17.Stream PositiveEncoding

abbrev handlerTy := PositiveEncoding.K

def param (t : Ty) :=
  Ty.all (.arr N (.arr (.var 0) (.arr handlerTy (.arr N t))))

def useAt (t : Tm) (i : Nat) :=
  app (app (app (inst t (.var 0)) (var (i+2))) (var (i+1))) (var i)

def supply (m t d : Tm) : Tm :=
  lam N (gen (lam (.var 0) (lam handlerTy
    (app (app (app (inst m N)
      (lam N (app (app (inst (var 0) (.var 0)) (var 2))
        (app (useAt t 1) (var 0))))) (useAt d 0)) (var 2)))))

def direct (t d : Tm) := supply (var 0) t d
def via (j t d : Tm) := supply (app (app (inst j (.var 0)) (var 1)) (var 0)) t d

theorem supplyTyped {m t d} (l : Has 1 [handlerTy,.var 0,N] m handlerTy)
    (ht : Has 0 [] t (param handlerTy)) (hd : Has 0 [] d (param W)) :
    Has 0 [] (supply m t d) (.arr N N) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have k : handlerTy.ok 1 := nOK.2.1
  have x : Has 1 [N,handlerTy,.var 0,N] (var 0) N := .var rfl
  have t₁ : Has 1 [N,handlerTy,.var 0,N] (useAt t 1) (.arr N handlerTy) :=
    .app (.app (.app (.inst ((more ht).append _) a) (.var rfl)) (.var rfl)) (.var rfl)
  have d₁ : Has 1 [handlerTy,.var 0,N] (useAt d 0) (.arr N W) :=
    .app (.app (.app (.inst ((more hd).append _) a) (.var rfl)) (.var rfl)) (.var rfl)
  exact .lam nOK (.gen (.lam a (.lam k (.app (.app (.app (.inst l (larger nOK))
    (.lam (larger nOK) (.app (.app (.inst x a) (.var rfl)) (.app t₁ x)))) d₁) (.var rfl)))))

theorem directTyped {t d} (ht : Has 0 [] t (param handlerTy)) (hd : Has 0 [] d (param W)) :
    Has 0 [] (direct t d) (.arr N N) :=
  supplyTyped (.var rfl) ht hd

theorem viaTyped {j t d} (hj : Has 0 [] j (builder W))
    (ht : Has 0 [] t (param handlerTy)) (hd : Has 0 [] d (param W)) :
    Has 0 [] (via j t d) (.arr N N) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  exact supplyTyped (.app (.app (.inst ((more hj).append _) a) (.var rfl)) (.var rfl)) ht hd

def zero := gen (lam (.var 0) (lam handlerTy (var 1)))

/-- An actual open zero law at this N, with the prescribed E. -/
theorem firstAlone : Has 0 [] zero N ∧
    Has 0 [] (lam cell (lam (seq N) (lam N (var 2)))) (selector N N) ∧
    Conv (app (app (app (lam cell (lam (seq N) (lam N (var 2)))) (var 0)) (var 1)) zero)
      (var 0) := by
  refine ⟨.gen (.lam nOK.1 (.lam nOK.2.1 (.var rfl))),
    .lam okCell (.lam ⟨nOK,okCell⟩ (.lam nOK (.var rfl))),?_⟩
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  exact Conv.beta _ _ _

end F17.ChildTransform
