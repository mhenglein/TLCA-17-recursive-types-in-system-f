import FrontierResearch.PackageDepth.Bridge
import FrontierResearch.PackageDepth.Price

/-! The base type M, its open step and every later-star observation are evaluated in the same frame. -/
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
namespace Bottom
open ChoiceUnions (World Pair reaches here below chain key keyOK)
open BranchOffers (star View Live constant)
variable {m n : Nat} {L : Labels} {V : Table Space} {i j k : Space}

theorem isM (m) : read (value floor m M) = Floor.mendE m := by
  rw [value,bridge _ _ _ (baseOK floor)]
  rfl

theorem isFold (m) (Y : View) (h : Live Y) :
    read (field floor m (write Y) (write Y)) = Floor.foldE m Y := by
  let σ := front (write Y) (base floor)
  have v : ∀ i, live order (σ i) := by
    rintro (_|i)
    · exact liveAt.mpr h
    exact baseOK floor i
  exact bridge m alg σ v

theorem atStar (m t p z) :
    value floor m t (some (p,none)) z ↔ ChoiceUnions.test (star p) t none z := by
  change (read (value floor m t)).high p none z ↔ _
  rw [value,bridge _ _ _ (baseOK floor),high]
  rfl

theorem receives {s z} (h : BranchOffers.Signal s z) : Signal initial s z :=
  ⟨h.1,fun m p => (atStar m s p z).trans (h.2 p)⟩

end Bottom

end F17.PackageDepth
