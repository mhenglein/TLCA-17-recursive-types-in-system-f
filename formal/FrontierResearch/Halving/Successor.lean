import FrontierResearch.Halving.Pack

namespace F17.Halving
open Pure.Model Square
open Tags (bot cb ap codes closedAp absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (two goodTwo hi)
open Numerals (numeral loop countClosed computes)

/-- The body of Church successor, with one free numeral. -/
def body : Tm :=
  .gen (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
    (.app (.var 1) (.app (.app (.inst (.var 2) (.var 0)) (.var 1)) (.var 0)))))

def nextN (v : D) := Fibre.run body v

theorem nextFin {f} (h : Tags.Fin f) : Tags.Fin (fun y => nextN (f y)) :=
  Tags.finVal body (Tags.fixed _) (fun _ => h)

theorem nextClosed {v} (h : Closed v) : Closed (nextN v) :=
  Fibre.okRun _ _ h

theorem advance (v) {i f x} (hi : Closed i) (hf : Closed f) (hx : Closed x) :
    ap (ap (ap (nextN v) i) f) x = ap f (ap (ap (ap v i) f) x) := by
  unfold nextN Fibre.run body
  rw [Tags.val,eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) hi,
    Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) hf,
    Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) hx]
  rfl

theorem nextCount (n) : nextN (numeral n) = numeral (n+1) := by
  unfold nextN Fibre.run body
  rw [Tags.val]
  conv => rhs; unfold numeral
  apply Tags.absEq
  intro i hi
  rw [Tags.val]
  apply Tags.absEq
  intro f hf
  rw [Tags.val]
  unfold Numerals.countFn
  apply Tags.absEq
  intro x hx
  change ap f (ap (ap (ap (numeral n) i) f) x) = ap f (loop n f x)
  rw [numeral,eval (constFin _) hi,eval (Numerals.countFin _) hf]
  exact congrArg (ap f) (eval (Numerals.loopFin n (constFin f) finId) hx)

variable {W : Policy}

/-- Closure works on all related inputs, with no normal form premise. -/
theorem nextRel {z} (gz : good z) (r : NRel W z) :
    NRel W (fun j => nextN (z j)) := by
  intro i c w f gf h x gx u
  let q := act (act (act z (diag (codes.get i))) f) x
  have g : good q := fun j => closedAp (closedAp (closedAp (gz j) _) _) _
  have e : act (act (act (fun j => nextN (z j)) (diag (codes.get i))) f) x =
      act f q := funext fun j => advance _ (codes.valid i) (gf j) (gx j)
  rw [e]
  exact h q g (r i c w f gf h x gx u)

theorem self (W : Policy) (n) : NRel W (diag (numeral n)) := by
  intro i c _ f gf h x gx m
  let r (k : Nat) : Row := fun j => loop k (f j) (x j)
  have g (k) : good (r k) := fun j => Numerals.loopClosed k (gf j) (gx j)
  have a (k) : c.holds (r k) := by
    induction k with
    | zero => exact m
    | succ k ih => exact h _ (g k) ih
  have e : act (act (act (diag (numeral n)) (diag (codes.get i))) f) x = r n :=
    funext fun j => computes _ _ (gf j) (gx j)
  rw [e]
  exact a n

end F17.Halving
