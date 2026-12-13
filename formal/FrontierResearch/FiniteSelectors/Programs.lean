import FrontierResearch.FiniteSelectors.Carrier

/-! The carrier itself and both program types have closed inhabitants.
The constructor computes on zero and on an open successor argument. -/
namespace F17.FiniteSelectors.Programs
open Tm Carrier
open F17.Stream (larger liftClosed subst)
open Scott (G goodG inZero inSucc recTy)

/-- ΛA.λh. h (ΛB.λb:B.λu:U(A).u). -/
def seed (J) := gen (lam (handler (line J 0))
  (app (var 0) (gen (lam (.var 0) (lam ((line J 0).liftAt 0) (var 0))))))

theorem seedHas (J) : Has 0 [] (seed J) (M J) := by
  apply Has.gen
  apply Has.lam (show (handler (line J 0)).ok 1 from (valid J).1)
  apply Has.app (a := payload (line J 0)) (.var rfl)
  exact .gen (.lam (Nat.zero_lt_succ _) (.lam (Ty.up (okLine J) 0) (.var rfl)))

/-- c p = p[M] seed (λm:M.m). -/
def codeM (J) := lam (G (M J))
  (app (app (inst (var 0) (M J)) (seed J)) (lam (M J) (var 0)))

theorem codeHas (J) : Has 0 [] (codeM J) (.arr (G (M J)) (M J)) := by
  apply Has.lam (goodG (valid J))
  exact .app (a := .arr (M J) (M J))
    (.app (Scott.useG (n := M J) (.var rfl) (valid J)) ((seedHas J).append _))
    (.lam (valid J) (.var rfl))

theorem codeActs (J) :
    Conv (app (codeM J) (inZero (M J))) (seed J) ∧
    Conv (app (codeM J) (app (inSucc (M J)) (var 0))) (var 0) := by
  have e (x) : Conv (app (codeM J) x)
      (app (app (inst x (M J)) (seed J)) (lam (M J) (var 0))) := by
    apply Conv.trans (Conv.beta _ _ _)
    simp [put,subst (seedHas J)]
    exact .refl
  refine ⟨(e _).trans (Scott.onZero _ _ _ _),(e _).trans ?_⟩
  exact (Scott.onSucc _ _ _ _ 0).trans (Conv.beta _ _ _)

/-- r[Y] g m = g[Y] (λ_:Y.m) (λy:Y.y) zero_Y.
inZero inserts its type under Z, where Y has index one. -/
def readM (J) := gen (lam (Scott.alg (M J) (.var 0)) (lam (M J)
  (app (app (app (inst (var 1) (.var 0)) (lam (.var 0) (var 1)))
    (lam (.var 0) (var 0))) (inZero (.var 1)))))

theorem readHas (J) : Has 0 [] (readM J) (recTy (M J)) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have x : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have z : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  have v : Ty.ok 1 (Scott.alg (M J) (.var 0)) :=
    ⟨⟨x,Ty.up (larger (valid J)) 0⟩,⟨x,z⟩,goodG x,z⟩
  simp only [recTy,Scott.scheme,liftClosed (valid J)]
  apply Has.gen
  apply Has.lam v
  apply Has.lam (larger (valid J))
  have g : Has 1 [M J,Scott.alg (M J) (.var 0)] (var 1) (Scott.alg (M J) (.var 0)) := .var rfl
  have h := Has.inst g y
  simp only [Ty.put,Ty.cancel,Tower.Option.replacement] at h
  exact .app (.app (.app h (.lam y (.var rfl))) (.lam y (.var rfl)))
    (.gen (.lam x (.lam ⟨z,x⟩ (.var rfl))))

theorem inhabited (J) :
    Has 0 [] (seed J) (M J) ∧ Has 0 [] (codeM J) (.arr (G (M J)) (M J)) ∧
    Has 0 [] (readM J) (Interaction.recursion (M J) (G (.var 0))) :=
  ⟨seedHas J,codeHas J,readHas J⟩

theorem excluded (J) {c r} (p : Has 0 [] c (.arr (G (M J)) (M J)))
    (v : Has 0 [] r (recTy (M J))) : ¬ Algebra.Law (M J) c r :=
  exclusion (f := G (.var 0)) J p v

end F17.FiniteSelectors.Programs
