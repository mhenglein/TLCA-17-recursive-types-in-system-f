import FrontierResearch.SelectorReader.Carrier

/-! The carrier itself and both program types have closed inhabitants.
The constructor computes on zero and on an open successor argument. -/
namespace F17.SelectorReader.Programs
open Tm Carrier
open FiniteSelectors.Carrier (handler payload)
open F17.Stream (larger liftClosed subst)
open Scott (G goodG inZero inSucc recTy)

/-- ΛA.λh. h (ΛZ.λb:Z.λu:U(A).u). -/
def seed := gen (lam (handler arg)
  (app (var 0) (gen (lam (.var 0) (lam (arg.liftAt 0) (var 0))))))

theorem seedHas : Has 0 [] seed M := by
  apply Has.gen
  apply Has.lam (show (handler arg).ok 1 from okM.1)
  apply Has.app (a := payload arg) (.var rfl)
  exact .gen (.lam (Nat.zero_lt_succ _) (.lam (Ty.up okArg 0) (.var rfl)))

/-- c p = p[M] seed (λm:M.m). -/
def codeM := lam (G M)
  (app (app (inst (var 0) M) seed) (lam M (var 0)))

theorem codeHas : Has 0 [] codeM (.arr (G M) M) := by
  apply Has.lam (goodG okM)
  exact .app (a := .arr M M)
    (.app (Scott.useG (n := M) (.var rfl) okM) (seedHas.append _))
    (.lam okM (.var rfl))

theorem codeActs :
    Conv (app codeM (inZero M)) seed ∧
    Conv (app codeM (app (inSucc M) (var 0))) (var 0) := by
  have e (x) : Conv (app codeM x)
      (app (app (inst x M) seed) (lam M (var 0))) := by
    apply Conv.trans (Conv.beta _ _ _)
    simp [put,subst seedHas]
    exact .refl
  refine ⟨(e _).trans (Scott.onZero _ _ _ _),(e _).trans ?_⟩
  exact (Scott.onSucc _ _ _ _ 0).trans (Conv.beta _ _ _)

/-- r[Y] g m = g[Y] (λ_:Y.m) (λy:Y.y) zero_Y.
inZero inserts its type under Z, where Y has index one. -/
def readM := gen (lam (Scott.alg M (.var 0)) (lam M
  (app (app (app (inst (var 1) (.var 0)) (lam (.var 0) (var 1)))
    (lam (.var 0) (var 0))) (inZero (.var 1)))))

theorem readHas : Has 0 [] readM (recTy M) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have x : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have z : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  have v : Ty.ok 1 (Scott.alg M (.var 0)) :=
    ⟨⟨x,Ty.up (larger okM) 0⟩,⟨x,z⟩,goodG x,z⟩
  simp only [recTy,Scott.scheme,liftClosed okM]
  apply Has.gen
  apply Has.lam v
  apply Has.lam (larger okM)
  have g : Has 1 [M,Scott.alg M (.var 0)] (var 1) (Scott.alg M (.var 0)) := .var rfl
  have h := Has.inst g y
  simp only [Ty.put,Ty.cancel,Tower.Option.replacement] at h
  exact .app (.app (.app h (.lam y (.var rfl))) (.lam y (.var rfl)))
    (.gen (.lam x (.lam ⟨z,x⟩ (.var rfl))))

theorem inhabited :
    Has 0 [] seed M ∧ Has 0 [] codeM (.arr (G M) M) ∧
    Has 0 [] readM (Interaction.recursion M (G (.var 0))) :=
  ⟨seedHas,codeHas,readHas⟩

theorem excluded {c r} (p : Has 0 [] c (.arr (G M) M))
    (v : Has 0 [] r (recTy M)) : ¬ Algebra.Law M c r :=
  exclusion (f := G (.var 0)) p v

end F17.SelectorReader.Programs
