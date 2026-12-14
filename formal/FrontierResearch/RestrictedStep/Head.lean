import FrontierResearch.RestrictedStep.Pass

namespace F17.RestrictedStep
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero validZero allowedZero)
open SelectedAnswers (Y shift)

/-- Keep the context of Algebra.Law: p at index zero, g at one. The
    expression h in the recursive argument position is unrestricted. -/
def head (u : Ty) (h : Tm) :=
  app (app (app (inst (var 1) u) (inst ident u)) h) (var 0)
def offer (u : Ty) (d : Mode) (m : Tm) :=
  app (m.liftAt 1) ((view u d).liftAt 0)
def body (u : Ty) (d : Mode) (b : Ty) := Ty.arr (access u d) b
def tests := push pulse (push step zero)
theorem testsOK : Valid tests := (validZero.pushD stepClosed).pushD (cp _)

theorem observed (u h) : val (head u h) zero tests = point .ground := by
  have i : val (inst ident u) zero tests = Joins.identity := by
    rw [val]
    exact eval (constFin Joins.identity) (closedTag u validZero)
  change ap (ap (ap (ap step (tag u zero)) (val (inst ident u) zero tests))
    (val h zero tests)) pulse = _
  rw [i,step,Algebra.runStep _ _ _ (closedTag u validZero) Joins.ci
    (closedVal h validZero testsOK) (show Closed pulse from cp _),hit]
  rw [Joins.identity,eval finId (cp _),eval finId (cp _)]

theorem offered {t : Ty} {n Γ d m b} (ok : safe d)
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (body (t.liftAt 0) d b)) :
    holds codes onlyZero b (assign t) (val (offer (t.liftAt 0) d m) zero tests) := by
  have good : Matches codes onlyZero (assign t) (P (t.liftAt 0) :: Γ) (push pulse zero) := by
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; exact pulsePass _ _
    | succ => exact basic _ _ _ _
  have f := fundamental hm (show onlyZero 0 from rfl) validZero
    (validZero.pushD (cp _)) allowedZero good
  have e : val (m.liftAt 1) zero tests = val m zero (push pulse zero) := by
    rw [tests,← insert_zero step,← insert_next,upTm]
  have a : val ((view (t.liftAt 0) d).liftAt 0) zero tests =
      val (view (t.liftAt 0) d) zero (push step zero) := by
    rw [tests,← insert_zero,upTm]
  rw [offer,val,e,a]
  exact f _ (closedVal _ validZero (validZero.pushD stepClosed)) (viewPass ok t validZero)

/-- Even on the constructor, no program that uses the step only through
    this interface can give the demanded head. No full law is assumed. -/
theorem noHead {t : Ty} {n Γ d m} (ok : safe d)
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (body (t.liftAt 0) d Y)) (h) :
    ¬ Conv (offer (t.liftAt 0) d m) (head (t.liftAt 0) h) := by
  intro e
  have v : (V t).holds (val (offer (t.liftAt 0) d m) zero tests) := offered ok hm
  rw [sound e validZero testsOK,observed] at v
  exact rejects t v

theorem direct {t : Ty} {n Γ d m} (ok : safe d)
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (body (t.liftAt 0) d Y)) {c r}
    (through : Conv (app (Algebra.foldAt r) (app (Algebra.under c) (var 0)))
      (offer (t.liftAt 0) d m)) : ¬ Algebra.Law t c r :=
  fun law => noHead ok hm (Algebra.foldAt r) (through.symm.trans law)

end F17.RestrictedStep
