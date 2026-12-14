import FrontierResearch.LayerRecovery.Collision
import FrontierResearch.Height.Chain

/-! A single request whose input graph is the limit of all finite
approximants. No fixed point of a typed System F operation is assumed. -/
namespace F17.LayerRecovery
open Pure.Model Diagonal
open Tags (ap absD eval closedAbs closedAp bot cb cp finAp constFin)
open Tags.Boundary (finId)
open CarrierAmplification (request closedRequest)
namespace Cycle

def branch (x : D) := ap (raw I make) (ask I x bot)
theorem closed (x) : Closed (branch x) := closedAp (closedRaw _ _) _

theorem branchFin {u} (h : Tags.Fin u) : Tags.Fin (fun x => branch (u x)) := by
  apply finAp (constFin _)
  have v : Tags.Fin (fun x => constant (u x)) := fun x a => h x (cod a)
  intro x a
  exact finAp (finAp (finAp (constFin _) v) (constFin _)) (constFin _)
    x (cod (cod a))

def wire (p : D) := branch (ap (ap p bot) bot)
def source := absD wire
theorem wireFin : Tags.Fin wire := branchFin (finAp (finAp finId (constFin _)) (constFin _))
theorem good : Closed source := closedAbs wireFin (fun _ _ => closed _)
theorem run {x} (c : Closed x) : Height.next source x = branch x := by
  rw [Height.next,source,eval wireFin (Height.constClosed c),wire,Height.constP,
    eval (constFin _) cb,eval (constFin _) cb]

abbrev approx := Height.chain source
abbrev loop := Height.limit source

theorem unfoldAt (i) : approx (i+1) = branch (approx i) := run (Height.chainClosed good i)
theorem equation : branch loop = loop :=
  (run (Height.limitClosed good)).symm.trans (Height.fixed source)

theorem finite (i) : Tree (approx i) := by
  induction i with
  | zero => exact .bottom
  | succ i h =>
    rw [unfoldAt]
    apply Tree.node I _ _ (constClosed (Height.chainClosed good i)) cb
    intro x cx
    rw [constant,eval (constFin _) cx]
    exact h

theorem invariant : fixed loop := by
  have u (i) : ap (raw I rebuild) (approx i) = approx i := unchanged (finite i)
  have f : Tags.Fin (ap (raw I rebuild)) := finAp (constFin _) finId
  funext a
  apply propext
  constructor
  · intro h
    obtain ⟨us,g,k⟩ := f _ a h
    obtain ⟨i,w⟩ := Height.atOneStage g
    exact ⟨i,(congrFun (u i) a).mp (k _ w)⟩
  rintro ⟨i,h⟩
  apply f.mono (x := approx i) (fun _ t => ⟨i,t⟩)
  rwa [u]

theorem recoveredLoop : ap (raw I read) loop = ask I loop bot := by
  have h : ∀ x, Closed x → fixed (ap (constant loop) x) := by
    intro x cx
    rw [constant,eval (constFin _) cx]
    exact invariant
  apply Eq.trans (congrArg (ap (raw I read)) equation.symm)
  exact (recovered (closedRequest _ _ _)).trans
    (preserved I (constClosed (Height.limitClosed good)) cb h)

end Cycle
end F17.LayerRecovery
