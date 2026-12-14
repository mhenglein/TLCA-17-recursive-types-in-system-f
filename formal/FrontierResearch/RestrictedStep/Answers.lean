import FrontierResearch.RestrictedStep.Head

namespace F17.RestrictedStep
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero validZero allowedZero Sel child)
open SelectedAnswers (Y)
open ActualAnswers (input depends actual right available)

def consumer (u : Ty) (d : Mode) := body u d (.arr (.arr Sel Y) Y)
def selected (r : Tm) (u : Ty) :=
  lam Sel (app ((Algebra.foldAt r).liftAt 0) (child (var 0) u (var 1)))
def useSelected (r m : Tm) (u : Ty) (d : Mode) :=
  app (offer u d m) (selected r u)

/-- Moving a closed program under Y and two term binders leaves its
    interpretation unchanged even in a larger environment. -/
theorem closedProgram {n Γ r t} (h : Has n [] r t) (x y : D) :
    val (Algebra.under r) zero (push x (push y Γ)) = Fibre.run r bot := by
  have z : insert 0 bot zero = zero := by rw [insert_zero]; funext i; cases i <;> rfl
  rw [Algebra.under,← insert_zero x,upTm,← insert_zero y,upTm]
  refine (congrArg (fun ξ => val (r.liftTy 0) ξ Γ) z.symm).trans ((upTy r 0 bot zero Γ).trans ?_)
  exact depends r h.bound zero _ _ (by simp)

theorem foldValue {n t r} (hr : Has n [] r (RType t)) :
    val (Algebra.foldAt r) zero tests = call r := by
  change ap (ap (val (Algebra.under r) zero (push pulse (push step zero))) bot) step = _
  rw [closedProgram hr]
  rfl

theorem selectedPass {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    holds codes onlyZero (.arr Sel Y) (assign t)
      (val (selected r (t.liftAt 0)) zero tests) := by
  intro s cs ps
  rw [selected,val,eval (finVal _ (fixed zero) (change tests)) cs]
  change (V t).holds (ap (val ((Algebra.foldAt r).liftAt 0) zero (push s tests))
    (ap (ap s (tag (t.liftAt 0) zero)) pulse))
  rw [← insert_zero,upTm,foldValue hr,erased ps,strict hr law]
  exact (V t).base

/-- The input whose image is tested is itself the source of all the
    selected answers. There is no independent x here. -/
theorem onConstructor {n t c r d m Γ}
    (hr : Has n [] r (RType t)) (ok : safe d)
    (hm : Has (n+1) (P (Ty.liftAt 0 t) :: Γ) m (consumer (t.liftAt 0) d))
    (e : Conv (app (Algebra.foldAt r) (app (Algebra.under c) (var 0)))
      (useSelected r m (t.liftAt 0) d)) : ¬ Algebra.Law t c r := by
  intro law
  have p := offered ok hm
  have v : (V t).holds (val (useSelected r m (t.liftAt 0) d) zero tests) :=
    p _ (closedVal _ validZero testsOK) (selectedPass hr law)
  have a : Conv (useSelected r m (t.liftAt 0) d) (head (t.liftAt 0) (Algebra.foldAt r)) :=
    e.symm.trans law
  rw [sound a validZero testsOK,observed] at v
  exact rejects t v

-- The original recovery question has context g,x,p,Γ.
def args (c : Tm) := push (input c pulse) zero
def env (c : Tm) := push step (args c)
def recover (r m : Tm) (u : Ty) (d : Mode) :=
  app (app (m.liftAt 0) (view u d)) (available r u)

theorem argsOK (c) : Valid (args c) := validZero.pushD (Fibre.okRun _ _ (cp _))
theorem envOK (c) : Valid (env c) := (argsOK c).pushD stepClosed

theorem actualValue {n t r} (hr : Has n [] r (RType t)) (c) :
    val (actual r) zero (env c) = call r := by
  change ap (ap (val (Algebra.under r) zero (push step (push (input c pulse) zero))) bot) step = _
  rw [closedProgram hr]
  rfl

theorem answerPass {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    holds codes onlyZero (.arr Sel Y) (assign t)
      (val (available r (t.liftAt 0)) zero (env c)) := by
  intro s cs ps
  rw [available,val,eval (finVal _ (fixed zero) (change (env c))) cs]
  change (V t).holds (ap (val ((actual r).liftAt 0) zero (push s (env c)))
    (ap (ap s (tag (t.liftAt 0) zero)) bot))
  rw [← insert_zero,upTm,actualValue hr,SelectedCalls.cleared ps,strict hr law]
  exact (V t).base

theorem impossible {n t c r m Γ d} (hc : Has n [] c (.arr (P t) t))
    (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) (ok : safe d)
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (consumer (t.liftAt 0) d)) :
    ¬ Conv (recover r m (t.liftAt 0) d) (right r) := by
  have good : Matches codes onlyZero (assign t) (t.liftAt 0 :: P (t.liftAt 0) :: Γ)
      (args c) := by
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; rw [assign,weaken]; exact admitted hc
    | succ => exact basic _ _ _ _
  have f := fundamental hm (show onlyZero 0 from rfl) validZero (argsOK c) allowedZero good
  have v : (V t).holds (val (recover r m (t.liftAt 0) d) zero (env c)) := by
    have e : val (m.liftAt 0) zero (env c) = val m zero (args c) := by
      rw [env,← insert_zero,upTm]
    rw [recover,val,val,e]
    exact f _ (closedVal _ validZero (envOK c)) (viewPass ok t (argsOK c))
      _ (closedVal _ validZero (envOK c)) (answerPass hr law)
  intro e
  rw [sound e validZero (envOK c),right,val,actualValue hr] at v
  change (V t).holds (ap (call r) (input c pulse)) at v
  rw [observes hr law (p := pulse) (cp _),hit] at v
  exact rejects t v

end F17.RestrictedStep
