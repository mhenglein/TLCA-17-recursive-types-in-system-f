import FrontierResearch.RestrictedStep.Interface

namespace F17.RestrictedStep
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero validZero)
open SelectedAnswers (Y)

def total : Can := ⟨fun _ => True,trivial⟩
def safe : Mode → Prop
  | .constant | .forward => True
  | .both => False

theorem old (t q) :
    holds codes onlyZero ((t.liftAt 0).liftAt 0) (extendAt 0 q (assign t)) =
      (V t).holds := by
  rw [weaken,assign,weaken]
  rfl

/-- The actual type argument X has tag zero. At that tag test Z with
    the total predicate, independently of the predicate at X. -/
theorem range {t d q a ρ} (ok : safe d)
    (ha : holds codes onlyZero (request ((t.liftAt 0).liftAt 0) d)
      (extendAt 0 q (assign t)) a)
    {x} (cx : Closed x) :
    (V t).holds (ap (val (first d) (push bot zero) (push a ρ)) x) := by
  cases d with
  | both => exact False.elim ok
  | constant =>
    rw [first,val,eval (finVal _ (fixed _) (change _)) cx]
    rw [request,old] at ha
    exact ha
  | forward =>
    have works : holds codes onlyZero (.arr (.var 1) (.var 0))
        (extendAt 0 total (extendAt 0 q (assign t))) Joins.identity :=
      fun _ _ _ => trivial
    have out := ha 0 rfl total Joins.identity Joins.ci works x cx trivial
    rw [weaken,old] at out
    exact out

/-- A single unrestricted application to the identity need not pass.
    The step itself is only a closed graph used in conversion soundness. -/
theorem badIdentity (t) :
    ¬ (V t).holds (ap (ap (ap (ap step bot) Joins.identity) bot) pulse) := by
  rw [step,Algebra.runStep _ _ _ cb Joins.ci cb (show Closed pulse from cp _),hit]
  rw [Joins.identity,eval finId (cp _),eval finId (cp _)]
  exact rejects t

theorem viewPass {d} (ok : safe d) (t) {ρ} (v : Valid ρ) :
    holds codes onlyZero (access (t.liftAt 0) d) (assign t)
      (val (view (t.liftAt 0) d) zero (push step ρ)) := by
  intro i hi q a ca ha h ch _ p cp' _
  change i = 0 at hi
  subst i
  rw [view,val,eval (finVal _ (change _) (fixed _)) (codes.valid 0),
    val,eval (finVal _ (fixed _) (change _)) ca]
  let f := val (first d) (push bot zero) (push a (push step ρ))
  have cf : Closed f :=
    closedVal _ (validZero.pushD cb) ((v.pushD stepClosed).pushD ca)
  change (V t).holds (ap (ap (ap (ap step bot) f) h) p)
  rw [step,Algebra.runStep _ _ _ cb cf ch cp']
  rw [Joins.identity,eval finId (closedAp cf _)]
  exact range (ρ := push step ρ) ok ha (closedAp (closedAp cp' _) _)

end F17.RestrictedStep
