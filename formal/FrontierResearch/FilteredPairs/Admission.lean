import FrontierResearch.FilteredPairs.Transfer

namespace F17.Layered.PairLaw.Filtered
open Pure.Model
open Tags (Can codes ap bot cb cp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The first interpretation is tested at a fixed choice for A. Only
then do we choose the index used throughout the second typing proof. -/
theorem member {c} (hc : Has 0 [] c (.arr (P N) N)) : Member c := by
  intro t ot i A α q h x cx px ex y cy xy
  obtain ⟨bound,ev⟩ := h.1
  let j := bound + i
  have early : lifted j i A = A := if_neg (by dsimp [j]; omega)
  have same : α (j+1) = A := ev _ (by dsimp [j]; omega)
  have p := closedTerm hc c j bot cb (Tags.basic _ _ _ _)
    (fun _ => Tags.basic _ _ _ _) (Tags.basic _ _ _ _) (Refine.basic _ _ _ _)
    bot cb (basic _ _ _ _ _ _ _ _)
    t ot i A α _ _ q (liftChoice hc j h)
  rw [early] at p
  exact p x cx px ex px (fun u cu pu _ => px u cu pu) y cy (handler hc same xy)

/-- Every closed constructor, every closed recursor, one representation. -/
theorem exclusion {c r} (hc : Has 0 [] c (.arr (P N) N))
    (hr : Has 0 [] r (Interaction.recursion N (P a))) : ¬ Algebra.Law N c r :=
  criterion hc hr (member hc)

end F17.Layered.PairLaw.Filtered
