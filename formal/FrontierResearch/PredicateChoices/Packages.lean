import FrontierResearch.PredicateChoices.Outer

namespace F17.PredicateChoices.Field
open Pure.Model Diagonal
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval extendAt initial)
open Tags.Boundary (finId)
open F17.FiniteSpecialisation (a)
open MenuDiagonal (J)

def left d z := trial d (field (recorder 0 z))
def right d z := trial d (field (binary z))

theorem leftFin (d) : Tags.Fin (left d) :=
  trialFin d (fieldFin (payloadFin 1 finId))

theorem rightFin (d) : Tags.Fin (right d) := by
  have u : Tags.Fin binary := fun x t =>
    recordFin 0 finId (constFin (hull (dom t))) (constFin (hull (dom (cod t))))
      (constFin (replace (hull (dom (cod (cod t)))))) x (cod (cod (cod t)))
  exact trialFin d (fieldFin u)

open F17.FiniteSpecialisation in
theorem packages {W d M} (w : exactLabels W d M) (u : ∀ q, W vv q) (z : Value) :
    (J W Joint.N (left d z.1) ↔ demand M 0 z) ∧
    (J W Binary.N (right d z.1) ↔ demand M 0 z) := by
  constructor
  · apply detect w (fieldGood _) (Joint.L a)
    intro A σ
    exact (reads _ _ _ _ (Joint.P a) (Joint.K a) (recorderGood _ z.2)).trans
      (fails w u 0 A z σ)
  apply detect w (fieldGood _) (Binary.L a)
  intro A σ
  exact (reads _ _ _ _ (Binary.F a) (Binary.K a) (binaryGood z.2)).trans
    (bin w u A z σ)

open F17.FiniteSpecialisation in
theorem reductions (d) :
    ∃ f g : D, Closed f ∧ Closed g ∧ ∀ W M, exactLabels W d M → (∀ q, W vv q) →
      ∀ z : Value, (J W Joint.N (ap f z.1) ↔ demand M 0 z) ∧
      (J W Binary.N (ap g z.1) ↔ demand M 0 z) := by
  refine ⟨absD (left d),absD (right d),closedAbs (leftFin d) (fun _ _ => trialGood _ _),
    closedAbs (rightFin d) (fun _ _ => trialGood _ _),?_⟩
  intro W M w u z
  rw [eval (leftFin _) z.2,eval (rightFin _) z.2]
  exact packages w u z

end F17.PredicateChoices.Field
