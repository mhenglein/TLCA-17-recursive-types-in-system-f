import FrontierResearch.SelectorArrows.Carrier

/-! The carrier itself and both program types have closed inhabitants.
The constructor computes on zero and on an open successor argument. -/
namespace F17.SelectorArrows.Programs
open Tm Carrier
open FiniteSelectors.Carrier (handler payload)
open F17.Stream (larger liftClosed subst)
open Scott (G goodG inZero inSucc recTy)

/-- ΛA.λh. h (ΛB.λb:B.λu:U(A).u). -/
def seed (i) := gen (lam (handler (arg i))
  (app (var 0) (gen (lam (.var 0) (lam ((arg i).liftAt 0) (var 0))))))

theorem seedHas (i) : Has 0 [] (seed i) (M i) := by
  apply Has.gen
  apply Has.lam (show (handler (arg i)).ok 1 from (valid i).1)
  apply Has.app (a := payload (arg i)) (.var rfl)
  exact .gen (.lam (Nat.zero_lt_succ _) (.lam (Ty.up (okArg i) 0) (.var rfl)))

/-- c p = p[M] seed (λm:M.m). -/
def codeM (i) := lam (G (M i))
  (app (app (inst (var 0) (M i)) (seed i)) (lam (M i) (var 0)))

theorem codeHas (i) : Has 0 [] (codeM i) (.arr (G (M i)) (M i)) := by
  apply Has.lam (goodG (valid i))
  exact .app (a := .arr (M i) (M i))
    (.app (Scott.useG (n := M i) (.var rfl) (valid i)) ((seedHas i).append _))
    (.lam (valid i) (.var rfl))

theorem codeActs (i) :
    Conv (app (codeM i) (inZero (M i))) (seed i) ∧
    Conv (app (codeM i) (app (inSucc (M i)) (var 0))) (var 0) := by
  have e (x) : Conv (app (codeM i) x)
      (app (app (inst x (M i)) (seed i)) (lam (M i) (var 0))) := by
    apply Conv.trans (Conv.beta _ _ _)
    simp [put,subst (seedHas i)]
    exact .refl
  refine ⟨(e _).trans (Scott.onZero _ _ _ _),(e _).trans ?_⟩
  exact (Scott.onSucc _ _ _ _ 0).trans (Conv.beta _ _ _)

/-- r[Y] g m = g[Y] (λ_:Y.m) (λy:Y.y) zero_Y.
inZero inserts its type under Z, where Y has index one. -/
def readM (i) := gen (lam (Scott.alg (M i) (.var 0)) (lam (M i)
  (app (app (app (inst (var 1) (.var 0)) (lam (.var 0) (var 1)))
    (lam (.var 0) (var 0))) (inZero (.var 1)))))

theorem readHas (i) : Has 0 [] (readM i) (recTy (M i)) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have x : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have z : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  have v : Ty.ok 1 (Scott.alg (M i) (.var 0)) :=
    ⟨⟨x,Ty.up (larger (valid i)) 0⟩,⟨x,z⟩,goodG x,z⟩
  simp only [recTy,Scott.scheme,liftClosed (valid i)]
  apply Has.gen
  apply Has.lam v
  apply Has.lam (larger (valid i))
  have g : Has 1 [M i,Scott.alg (M i) (.var 0)] (var 1) (Scott.alg (M i) (.var 0)) := .var rfl
  have h := Has.inst g y
  simp only [Ty.put,Ty.cancel,Tower.Option.replacement] at h
  exact .app (.app (.app h (.lam y (.var rfl))) (.lam y (.var rfl)))
    (.gen (.lam x (.lam ⟨z,x⟩ (.var rfl))))

theorem inhabited (i) :
    Has 0 [] (seed i) (M i) ∧ Has 0 [] (codeM i) (.arr (G (M i)) (M i)) ∧
    Has 0 [] (readM i) (Interaction.recursion (M i) (G (.var 0))) :=
  ⟨seedHas i,codeHas i,readHas i⟩

theorem excluded (i) {c r} (p : Has 0 [] c (.arr (G (M i)) (M i)))
    (v : Has 0 [] r (recTy (M i))) : ¬ Algebra.Law (M i) c r :=
  exclusion (f := G (.var 0)) i p v

end F17.SelectorArrows.Programs
