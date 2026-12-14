import FrontierResearch.ChurchDepth.Choices

/-! Reduce the full encoder table to an upper bound for its one application of the action on D. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

def image (W : Web) : Value W.D (Ledger W) :=
  let ξ := shift W.D (push (shift W.D (empty W.L (Bag W.D))))
  let ρ := push (shift W.L (push (empty W.D (Bag W.D))))
  ap W.tm (val W (liftD church (.var 0)) ξ ρ) (val W extract ξ ρ)

theorem shapeOf (v : limited W (image W)) : Shape W enc := by
  intro p q h
  rw [table,raw,enc,val,unroll,val,val,val,val,val,val,val] at h
  exact inspect v h

theorem noDecoderOf (u : Shape forest enc) {d : Tm} (h : d.bound 0) :
    ¬ LeftInv d enc := noRaw (lost u) typed.1.bound h

theorem noLawOf (u : Shape forest enc) {r : Tm}
    (v : Has 0 [] r (Interaction.recursion church (D a))) :
    ¬ Algebra.Law church enc r := by
  intro h
  have l := PackageDepth.Body.split ok typed.1 v h
  exact noDecoderOf u l.decode.bound l.left

end F17.ChurchDepth
