import FrontierResearch.PartialSelection.Injection

/-! One fixed closed type meets the all-heights necessary condition and escapes every finite package bound. -/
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

def exampleType := F (eitherT (box Jty) carrier)

theorem closed : exampleType.ok 0 :=
  NestedChoices.okF (well (LimitedOffers.okBox BinderPrices.jOK) ok)

theorem allHeights : Unbounded exampleType := by
  intro n
  cases n with
  | zero =>
    obtain ⟨_,h⟩ := start
    exact ⟨_,liftF (leftGap carrier h)⟩
  | succ n =>
    obtain ⟨_,h⟩ := successor n
    exact ⟨_,liftF (rightGap (box Jty) h)⟩

theorem outside {f g} (w : Embeds 0 t M f g) (k) :
    ¬ Embeds 0 exampleType (boxes t k) e d :=
  avoids allHeights w k

theorem result :
    ∃ r : Ty, r.ok 0 ∧ Unbounded r ∧
      ∀ t f g, Embeds 0 t M f g → ∀ k e d, ¬Embeds 0 r (boxes t k) e d :=
  ⟨exampleType,closed,allHeights,fun _ _ _ w k _ _ => outside w k⟩

theorem smaller :
    carrier.ok 0 ∧ (∀ k e d, ¬ Embeds 0 carrier (boxes M k) e d) ∧
      ∀ e d, ¬ Embeds 0 (F (box carrier)) carrier e d :=
  ⟨ok,fun k _ _ => escapes (self LimitChoices.Iteration.ok) k,fun _ _ => noRecovery⟩

end F17.PartialSelection
