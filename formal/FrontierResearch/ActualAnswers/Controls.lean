import FrontierResearch.ActualAnswers.Typing

namespace F17.ActualAnswers
open Tm FiniteSpecialisation
open FiniteSpecialisation.Joint (N)
open SelectedCalls (Sel diagonal)
open SelectedAnswers (Y follow)

-- With open g,x,p, the selected diagonal child is p[P N] p.
def chosen := app (actual Joint.Probes.control) (app (inst (var 2) (P N)) (var 2))
def ask := left Joint.Probes.control follow N
def shown := app (direct Joint.Probes.control) (available Joint.Probes.control N)

theorem choose : Conv ask chosen := by
  let r := Joint.Probes.control
  refine Conv.trans (Conv.beta (.arr Sel Y) (app (var 0) diagonal) (available r N)) ?_
  change Conv (app (available r N) diagonal) chosen
  refine Conv.trans (Conv.beta Sel (body r N) diagonal) ?_
  rw [body,put,Packing.dropTm]
  exact .app .refl (Check.norm 8 (put 0 diagonal (SelectedCalls.child (var 0) N (var 3)))).property

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem controls :
    Has 0 [] Joint.Probes.control (RType N) ∧
    Has 1 [N,P N] follow (.arr (.arr Sel Y) Y) ∧
    Has 1 (context N []) ask Y ∧ Has 1 (context N []) chosen Y ∧
    Conv ask chosen ∧ Has 1 (context N []) shown Y ∧
    Conv shown (right Joint.Probes.control) ∧ ¬ Algebra.Law N Joint.make Joint.Probes.control :=
  ⟨Joint.Probes.inhabited, Check.sound rfl, Check.sound rfl, Check.sound rfl, choose,
   Check.sound rfl, (visibleStep Joint.Probes.inhabited [] (available _ N)).2,
   Joint.Probes.noJoint Joint.Probes.inhabited⟩

end F17.ActualAnswers
