import FrontierResearch.PackageDepth.Raise
import FrontierResearch.PackageDepth.Read

/-! One rigid copy has an empty result path and agrees in every frame. -/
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

open scoped ChargedTests
open EmptyPath (emptyPath N)

def Copies (s : Ty) :=
  ∀ z, rigid forest s z → ∃ q, emptyPath q ∧ rigid forest s q ∧
    ∀ A m, sees A m s q ↔ sees A m s z

theorem copy (a : Embeds 0 t s e d) (f : Node → Node)
    (v : ∀ z, EmptyPath.absent (f z))
    (p : ∀ z, rigid forest s z → rigid forest t (f z))
    (k : ∀ A m z, sees A m t (f z) ↔ sees A m s z) : Copies s := by
  obtain ⟨g,_,b,h,_⟩ := EmptyPath.carry a
  intro z u
  exact ⟨_,h _ (v z),ChargedTests.forces a (b _) (p z u),
    fun A m => (through a (b _) A m).symm.trans (k A m z)⟩

theorem copyH (a : Embeds 0 (T s) s e d) : Copies s :=
  copy a LimitedOffers.sourceH LimitedOffers.absentH
    (fun _ h i => (LimitedOffers.priceH _ EmptyPath.zeroOK _ _ i).trans (h i))
    (fun A m => readH A m s)

theorem copyF (a : Embeds 0 (F s) s e d) : Copies s :=
  copy a N EmptyPath.always (fun _ => EmptyPath.retains) (fun A m => readF A m s)

end F17.PackageDepth
