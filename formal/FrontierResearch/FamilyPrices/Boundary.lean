import FrontierResearch.FamilyPrices.Control

/-! A specified child obstructs even one trace, using the two typing judgments alone. This is the C124 observation with its hypotheses reduced. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode endAt Jty Hom)
open FiniteSpecialisation.Relative (T)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
namespace Fold

open TraceRelabeling (forest leaf)
open ChoiceUnions (policy source onlyZero oneMore impossible lower transfer)
variable {e d : Tm}

theorem transports (c : Has 0 [] e (.arr (T Jty) Jty)) (v : Has 0 [] d (.arr Jty (T Jty)))
    {p q} (u : trace W e d p q) (m : ChoiceUnions.Policy W) (i) :
    ChoiceUnions.test m (T Jty) i p ↔ ChoiceUnions.test m Jty i q := by
  constructor
  · exact fun h => transfer W c m i u.1 ((fitsOne _ _).mpr h)
  intro h
  obtain ⟨k,b,z⟩ := u.2
  apply transfer W v m i b
  have y : fits (ChoiceUnions.test m Jty i) k :=
    ExactResources.suppliesZero (fun _ g => transfer W c m i g (fitsEmpty _)) z
  exact (addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩

theorem noTrace (c : Has 0 [] e (.arr (T Jty) Jty)) (v : Has 0 [] d (.arr Jty (T Jty)))
    (q) : ¬trace forest e d (source ChoiceUnions.child) q := by
  intro u
  exact impossible q (onlyZero u) (fun p => (transports c v u (policy p) none).symm.trans
    ((oneMore p Jty ChoiceUnions.child).trans (lower p)))

theorem missing :
    ¬ allAt forest (Tree forest) (source ChoiceUnions.child) :=
  fun h => noTrace typed.1 typed.2 _ (use h).2

theorem outside : ¬Tree forest ChoiceUnions.child :=
  fun h => missing (more h (single 0) (single 3) ChoiceUnions.y ChoiceUnions.y)

end Fold

end F17.FamilyPrices
