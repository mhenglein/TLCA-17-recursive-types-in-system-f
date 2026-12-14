import FrontierResearch.SelectedCalls.Controls

namespace F17.SelectedAnswers
open Pure.Model Tags Tags.Boundary Tm
open SelectedCalls (validZero allowedZero zero unrestricted passes distinct child)

def Y := Ty.var 0
def selectors (b : Ty) := Ty.all (.arr b (.var 0))
def answers (b : Ty) := Ty.arr (selectors b) Y
def query (t : Ty) := app (var 1) (child (var 0) t (var 3))
-- h,x,p,Γ. The selector binder shifts h and p by one.
def offer (b t : Ty) := lam (selectors b) (query t)
def target := app (var 0) (var 1)
def supplyTo (m : Tm) (b t : Ty) := app (m.liftAt 0) (offer b t)

def candidates := extendAt 0 tiny unrestricted
def inputs (t : Ty) := push (point (test t)) zero
def env (t : Ty) := push Joins.identity (inputs t)

theorem okInputs (t : Ty) : Valid (inputs t) := validZero.pushD (cp _)
theorem okEnv (t : Ty) : Valid (env t) := (okInputs t).pushD Joins.ci

theorem arguments (t p Γ) :
    Matches codes onlyZero candidates (Ty.liftAt 0 t :: p :: Γ) (inputs t) := by
  intro i a hi
  cases i with
  | zero =>
    simp at hi
    subst a
    rw [candidates,weaken]
    exact passes t
  | succ => exact basic _ _ _ _

/-- The actual open function of selected answers satisfies its arrow test
    even though the function h itself is not required to pass. -/
theorem passesOffer (b t : Ty) :
    holds codes onlyZero (answers b) candidates (val (offer b t) zero (env t)) := by
  intro u hu pu
  rw [offer,val,eval (finVal _ (fixed zero) (change (env t))) hu]
  change ap Joins.identity (ap (ap u (tag t zero)) bot) = bot
  have e : tag t zero = codes.get 0 := by cases t <;> rfl
  have r : ap (ap u (codes.get 0)) bot = bot := pu 0 rfl tiny bot cb (basic _ _ _ _)
  rw [e,r,Joins.identity,eval finId cb]

theorem forget (t m) :
    val (Tm.liftAt 0 m) zero (env t) = val m zero (inputs t) := by
  rw [env,← insert_zero,upTm]

/-- The result of the adapter must be bottom. Its input type p and its
    auxiliary context may be arbitrary. -/
theorem zeroResult {n Γ m b t p}
    (hm : Has n (Ty.liftAt 0 t :: p :: Γ) m (.arr (answers b) Y)) :
    val (supplyTo m b (t.liftAt 0)) zero (env t) = bot := by
  have f := fundamental hm (show onlyZero 0 from rfl) validZero (okInputs t) allowedZero
    (arguments t p Γ)
  rw [supplyTo,val,forget]
  exact f _ (closedVal _ validZero (okEnv t)) (passesOffer b (t.liftAt 0))

/-- At any carrier and body, the function of selected answers cannot give
    h x for fresh h, x, p. T lives outside the answer binder Y. -/
theorem impossible {n Γ m b t}
    (hm : Has (n+1) (Ty.liftAt 0 t :: Ty.put 0 (t.liftAt 0) b :: Γ) m
      (.arr (answers b) Y)) :
    ¬ Conv (supplyTo m b (t.liftAt 0)) target := by
  intro e
  have bad := (sound e validZero (okEnv t)).symm.trans (zeroResult hm)
  change ap Joins.identity (point (test t)) = bot at bad
  rw [Joins.identity,eval finId (cp _)] at bad
  exact distinct t bad

theorem reader {n Γ m t}
    (hm : Has (n+1) (Ty.liftAt 0 t :: P (t.liftAt 0) :: Γ) m
      (.arr (.arr SelectedCalls.Sel Y) Y)) :
    ¬ Conv (supplyTo m (P Y) (t.liftAt 0)) target := by
  apply impossible (n := n) (Γ := Γ)
  have e : Ty.put 0 (t.liftAt 0) (P Y) = P (t.liftAt 0) := rfl
  rw [e]
  exact hm

end F17.SelectedAnswers
