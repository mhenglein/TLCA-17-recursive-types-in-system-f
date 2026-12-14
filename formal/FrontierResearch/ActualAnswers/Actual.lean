import FrontierResearch.ActualAnswers.Observation
import FrontierResearch.Algebra.Typing

namespace F17.ActualAnswers
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero validZero unrestricted allowedZero Sel child cleared)
open SelectedAnswers (Y candidates)

-- In g,x,p,Γ, use the same closed r and fresh g on both sides.
def actual (r : Tm) := app (inst (Algebra.under r) Y) (var 0)
def body (r : Tm) (u : Ty) :=
  app ((actual r).liftAt 0) (child (var 0) u (var 3))
def available (r : Tm) (u : Ty) := lam Sel (body r u)
def left (r m : Tm) (u : Ty) := app (m.liftAt 0) (available r u)
def right (r : Tm) := app (actual r) (var 1)

def args (c : Tm) (t : Ty) := push (input c (probe t)) zero
def env (c : Tm) (t : Ty) := push (step t) (args c t)

theorem argsOK (c t) : Valid (args c t) := validZero.pushD (Fibre.okRun _ _ (cp _))
theorem envOK (c t) : Valid (env c t) := (argsOK c t).pushD (stepClosed t)

theorem value (t r c) :
    val (actual r) zero (env c t) = call t r := by
  have z : insert 0 bot zero = zero := by rw [insert_zero]; funext i; cases i <;> rfl
  have e : val (Algebra.under r) zero (env c t) = Fibre.run r bot := by
    rw [Algebra.under,env,args,← insert_zero,upTm,← insert_zero,upTm]
    exact (congrArg (fun ξ => val (r.liftTy 0) ξ zero) z.symm).trans
      (upTy r 0 bot zero zero)
  change ap (ap (val (Algebra.under r) zero (env c t)) bot) (step t) = _
  rw [e]
  rfl

theorem validAnswers {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    holds codes onlyZero (.arr Sel Y) candidates
      (val (available r (t.liftAt 0)) zero (env c t)) := by
  intro u hu pu
  rw [available,val,eval (finVal _ (fixed zero) (change (env c t))) hu]
  change ap (val ((actual r).liftAt 0) zero (push u (env c t)))
    (ap (ap u (tag (t.liftAt 0) zero)) bot) = bot
  rw [← insert_zero,upTm,value,cleared pu]
  exact strict hr law

/-- Conditional on the full open law, no term without g can recover the
    recursive answer at x from all the recursive answers selected from p. -/
theorem impossible {n t c r m Γ} (hc : Has n [] c (.arr (P t) t))
    (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (.arr (.arr Sel Y) Y)) :
    ¬ Conv (left r m (t.liftAt 0)) (right r) := by
  have good : Matches codes onlyZero candidates (t.liftAt 0 :: P (t.liftAt 0) :: Γ)
      (args c t) := by
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; rw [candidates,weaken]; exact admitted hc
    | succ => exact basic _ _ _ _
  have f := fundamental hm (show onlyZero 0 from rfl) validZero (argsOK c t)
    allowedZero good
  have z : val (left r m (t.liftAt 0)) zero (env c t) = bot := by
    have e : val (m.liftAt 0) zero (env c t) = val m zero (args c t) := by
      rw [env,← insert_zero,upTm]
    rw [left,val,e]
    exact f _ (closedVal _ validZero (envOK c t)) (validAnswers hr law)
  intro e
  have hit := (sound e validZero (envOK c t)).symm.trans z
  rw [right,val,value] at hit
  exact visible hr law hit

end F17.ActualAnswers
