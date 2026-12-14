import FrontierResearch.PackageDepth.Raise
import FrontierResearch.PackageDepth.FloorStep

/-! The unrestricted closed answers of the first frame also satisfy the induction hypothesis. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

open Bottom (read write isM isFold liveAt writeRead)

theorem stableM : Stable floor M := by
  intro m z h
  change (read (value floor m M)).now z at h
  change (read (value floor 0 M)).now z
  rw [isM] at h ⊢
  exact Floor.noGain m z h

theorem adjustM : Adjust floor := by
  intro l Y h
  have r := liveAt.mp h.1
  have g : fits (Floor.foldE 0 (read Y)).now l := by
    rw [← isFold 0 _ r,writeRead]
    exact h.2
  obtain ⟨Z,v,b,k,f⟩ := Floor.adjustHeld 4 r g
  refine ⟨write Z,⟨liveAt.mpr v,?_⟩,b,?_⟩
  · rw [← isFold 4 Z v] at f
    exact f
  rintro (_|⟨p,i⟩)
  · exact k.1
  exact k.2 p i (ChoiceUnions.below i)

end F17.PackageDepth
