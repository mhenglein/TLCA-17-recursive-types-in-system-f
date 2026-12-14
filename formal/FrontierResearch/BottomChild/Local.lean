import FrontierResearch.BottomChild.Guard

namespace F17.Layered.BottomChild.Local
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt
  closedVal)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open ReplyRange (const cc kc finConst arg)
open Request (ctor)
open Tm

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- E = ∀J. J → J. The child is called at the local J. -/
def E := Ty.all (.arr a a)
def B := H (.var 4)
-- In the body of the handler, r is first, then x, followed by ΓD.
def handler := Tm.lam (Q a) (FiniteSpecialisation.Joint.call (var 0) B (Tm.lam B (var 2))
  (Tm.lam a (var 12)) (Tm.lam (P B) (Tm.lam (.arr (FiniteSpecialisation.Joint.K B) B) (var 13))))
def localId := Tm.gen (Tm.lam a (app (inst (var 5) a) handler))
def fst := Tm.lam E (ReplyGrowth.body.liftAt 0)
def snd := Tm.lam a ((localId.liftAt 0).liftAt 0)
def last := Tm.lam (P E) (Tm.lam (.arr (FiniteSpecialisation.Joint.K E) E) (Tm.gen (Tm.lam a (var 0))))
def reply := Tm.lam (Q a) (FiniteSpecialisation.Joint.call (var 0) E fst snd last)
def make := ctor reply
def recover := app FiniteSpecialisation.Joint.decode (app make (var 0))
def iterate := app foldI (app make (var 0))

theorem typed : Has 4 ΓD reply (H a) := FiniteSpecialisation.Check.sound rfl
theorem old : Paired.Guard.covered 9 4 10 0 reply = false := rfl
theorem now : Guard.covered 9 4 10 reply = true := rfl

theorem controls :
    Has 0 [] make (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

theorem excluded {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N make r := Guard.excludes typed .refl typed now hr

end F17.Layered.BottomChild.Local
