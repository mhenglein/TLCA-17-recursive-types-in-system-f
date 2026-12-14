import FrontierResearch.ReplyFunctions.Examples

/-! A single lower handler for all private descriptions.
It returns a tree with a child even on the bottom package. -/
namespace F17.ReplyGrowth
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment
  absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low read readClosed readAt readPass constant constClosed constPass ΓD Good)
open Layered.Request

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def branch (q x : D) := Diagonal.grow (ap (ap read q) x)
def result (q) := absD (branch q)
def handler := absD result

theorem branchFin {f g} (p : Tags.Fin f) (r : Tags.Fin g) :
    Tags.Fin (fun t => branch (f t) (g t)) :=
  Halving.packFin (constFin Fibre.hi)
    (fun x z => finAp (finAp (constFin _) p) r x (cod (cod z)))

theorem resultFin : Tags.Fin result :=
  fun x z => branchFin finId (constFin (hull (dom z))) x (cod z)

theorem closed : Closed handler := by
  apply closedAbs resultFin
  intro q _
  exact closedAbs (branchFin (constFin q) finId) fun _ _ =>
    Halving.packClosed (cp _) (closedAbs (constFin _) fun _ _ =>
      closedAbs (constFin _) fun _ _ => closedAp (closedAp readClosed _) _)

theorem applyAt {q x} (cq : Closed q) (cx : Closed x) :
    ap (ap handler q) x = Diagonal.grow (ap (ap read q) x) := by
  rw [handler,eval resultFin cq,result,eval (branchFin (constFin _) finId) cx]
  rfl

theorem atBottom : ap handler bot ≠ bot := by
  intro e
  have p := applyAt cb cb
  rw [e,Tags.apBot,Layered.read,Tags.eval Layered.outFin cb,Layered.out] at p
  simp only [Tags.apBot] at p
  exact Diagonal.noFix Diagonal.answer.base p

theorem allowed (d) : low (H a) (add (name (large d)) seed) handler := by
  intro q cq pq x cx px
  rw [applyAt cq cx]
  exact Diagonal.builds (readPass (name (large d)) seed q cq pq x cx px)

def sample : Layered.Sample :=
  ⟨handler,fun e => atBottom (by rw [e,Tags.apBot]),closed,allowed⟩

end F17.ReplyGrowth
