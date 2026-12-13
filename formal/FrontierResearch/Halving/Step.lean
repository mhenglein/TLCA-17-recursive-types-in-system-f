import FrontierResearch.Halving.Successor

namespace F17.Halving
open Pure.Model Square
open Tags (bot cb ap codes closedAp absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (two goodTwo hi)
open Numerals (numeral loop countClosed computes)

variable {W : Policy}

structure TagsOK (W : Policy) : Prop where
  low : W 0 Instances.least
  left : ∃ c, W 1 c
  right : ∃ c, W 2 c

def seed := pack (numeral 0) (numeral 0)
def shift (v : D) := pack (obs v 2 bot) (nextN (obs v 1 bot))
def step := absD shift

theorem seeFin (i) : Tags.Fin (fun v => obs v i bot) :=
  finAp (finAp finId (constFin _)) (constFin _)

theorem shiftFin : Tags.Fin shift := packFin (seeFin _) (nextFin (seeFin _))

theorem seeClosed (i) {v} (h : Closed v) : Closed (obs v i bot) :=
  closedAp (closedAp h _) _

theorem stepClosed : Closed step :=
  closedAbs shiftFin (fun _ hv => packClosed (seeClosed _ hv) (nextClosed (seeClosed _ hv)))

theorem seedClosed : Closed seed := packClosed (countClosed _) (countClosed _)

theorem seedRel (W : Policy) : PRel W (diag seed) :=
  packed (self W 0) (self W 0)

theorem stepRel (w : TagsOK W) :
    holds W (.arr (P Six.natural) (P Six.natural)) Instances.start (diag step) := by
  intro z g r
  have e : act (diag step) z = fun j => shift (z j) := funext fun j => eval shiftFin (g j)
  rw [e]
  exact packed (readTag w.right r)
    (nextRel (fun j => seeClosed 1 (g j)) (readTag w.left r))

theorem halves (n) : loop n step seed =
    pack (numeral (n/2)) (numeral ((n+1)/2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,step,eval shiftFin (packClosed (countClosed _) (countClosed _))]
    unfold shift
    rw [readPack _ _ _ cb, readPack _ _ _ cb, if_neg (by decide : 2 ≠ 1),
      if_pos rfl, if_pos rfl, nextCount, show n/2+1 = (n+1+1)/2 by omega]

theorem leftHalf (n) : obs (loop n step seed) 1 bot = numeral (n/2) := by
  rw [halves,readPack _ _ _ cb,if_pos rfl]

theorem rightHalf (n) : obs (loop n step seed) 2 bot = numeral ((n+1)/2) := by
  rw [halves,readPack _ _ _ cb,if_neg (by decide : 2 ≠ 1),if_pos rfl]

end F17.Halving
