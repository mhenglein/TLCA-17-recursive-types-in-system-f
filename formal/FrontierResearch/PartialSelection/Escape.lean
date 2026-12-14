import FrontierResearch.PartialSelection.Witness

/-! A single successor above the proposed upper bound already excludes the smaller example from every tower. -/
namespace F17.PartialSelection
open PackageDepth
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

open EmptyPath (emptyPath N)
variable {f g : Tm}

theorem escapes (w : Embeds 0 t M f g) (k) : ¬ Embeds 0 carrier (boxes t k) e d := by
  obtain ⟨_,h⟩ := successor k
  exact fun u => unstable h (lowerStable u (above w adjustM stableM (Nat.le_succ k)))

theorem liftF (u : Leap A t z) : emptyPath (N z) ∧ Leap A (F t) (N z) :=
  ⟨fun _ v => (EmptyPath.emptySlot (EmptyPath.down (EmptyPath.always z) v)).1,
    EmptyPath.retains u.1,(readF A 4 t z).mpr u.2.1,
    (readF A 5 t z).mpr u.2.2.1,fun h => u.2.2.2 ((readF A 0 t z).mp h)⟩

theorem start : ∃ z, Leap floor (box Jty) z := by
  obtain ⟨_,u⟩ := BranchOffers.fromJ (self BinderPrices.jOK)
  exact ⟨_,liftOne BinderPrices.jOK (Bottom.receives u)⟩

end F17.PartialSelection
