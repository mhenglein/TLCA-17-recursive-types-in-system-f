import FrontierResearch.Six.Bound

/-! A control for the preceding finite observation argument. Church
numerals have infinitely many distinct rows in that very interpretation. -/
namespace F17.Numerals
open Pure.Model Tags Square
open Tags.Boundary (finId)

def loop : Nat → D → D → D
  | 0, _, x => x
  | n+1, f, x => ap f (loop n f x)

theorem loopFin (n) {f x} (hf : Tags.Fin f) (hx : Tags.Fin x) :
    Tags.Fin (fun y => loop n (f y) (x y)) := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact finAp hf ih

theorem loopClosed (n) {f x} (hf : Closed f) (hx : Closed x) :
    Closed (loop n f x) := by
  cases n with
  | zero => exact hx
  | succ => exact closedAp hf _

def countFn (n : Nat) (f : D) := absD (loop n f)
def numeral (n : Nat) := absD (fun _ => absD (countFn n))

theorem countFin (n) : Tags.Fin (countFn n) :=
  fun _ a => loopFin n finId (constFin (hull (dom a))) _ (cod a)

theorem countClosed (n) : Closed (numeral n) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (countFin n) (fun _ hf =>
    closedAbs (loopFin n (constFin _) finId) (fun _ hx => loopClosed n hf hx)))

theorem computes (n i) {f x} (hf : Closed f) (hx : Closed x) :
    ap (obs (numeral n) i f) x = loop n f x := by
  rw [obs,numeral,eval (constFin _) (codes.valid i),eval (countFin n) hf]
  exact eval (loopFin n (constFin _) finId) hx

def R (x y : D) :=
  Square.holds (Fibre.policy True) (.all Six.numeral) Fibre.σ (Fibre.two x y)

theorem self (n) : R (numeral n) (numeral n) := by
  intro i c _ f gf h x gx m
  let r (n : Nat) : Row := fun j => loop n (f j) (x j)
  have g (n) : good (r n) := fun j => loopClosed n (gf j) (gx j)
  have a (n) : c.holds (r n) := by
    induction n with
    | zero => exact m
    | succ n ih => exact h _ (g n) ih
  have e : act (act (act (Fibre.two (numeral n) (numeral n)) (diag (codes.get i))) f) x =
      r n := by
    funext j; cases j <;> exact computes _ _ (gf _) (gx _)
  rw [e]; exact a n

def shiftFn (x : D) := absD (fun _ => x)
def step := absD shiftFn

theorem shiftFin : Tags.Fin shiftFn := fun x a => finId x (cod a)
theorem stepClosed : Closed step :=
  closedAbs shiftFin (fun _ h => closedAbs (constFin _) (fun _ _ => h))

theorem advances (n) : loop n step (point (token 0)) = point (token n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,step,eval shiftFin (cp _)]
    apply Eq.trans _ (Tags.eta (cp (token (n+1))))
    apply Tags.absEq
    intro x hx
    exact (supply [] (token n) hx (by simp [Fits])).symm

def pairEq : Square.Can := ⟨fun x => x .a = x .b,rfl⟩

theorem distinguish {n m} (r : R (numeral n) (numeral m)) : n = m := by
  have u := r 0 pairEq (Fibre.zero _ _) (diag step) (fun _ => stepClosed)
    (fun _ _ e => congrArg (ap step) e) (diag (point (token 0))) (fun _ => cp _) rfl
  change ap (obs (numeral n) 0 step) (point (token 0)) =
    ap (obs (numeral m) 0 step) (point (token 0)) at u
  rw [computes _ _ stepClosed (cp _), computes _ _ stepClosed (cp _), advances, advances] at u
  apply Tags.unique
  exact show point (token n) (token m) from u.symm ▸ (Ent.refl : point (token m) (token m))

theorem infiniteRows : ¬ Fibre.Few R := by
  intro f
  obtain ⟨i,j,l,e⟩ := Fibre.repeatRow f numeral
  have a : R (numeral i) (numeral j) := (congrFun e _).mpr (self j)
  exact Nat.ne_of_lt l (distinguish a)

end F17.Numerals
