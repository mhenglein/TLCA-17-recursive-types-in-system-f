import FrontierResearch.EarlierChoice.Direct
import FrontierResearch.NestedChoices.Demand

/-! C125's disjointness token continues to test the same sets at the predecessor. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open NestedChoices (F sample detect)
open ChoiceUnions (need use omitArg y d input question maps look rightChoice marked
  rootFalse useAt bit key keyOK access)

theorem topInput (p : Pair) : (layer p laterOnly).thenAt none input := by
  rw [layerHigh,ChoiceUnions.layer,input,look]
  rintro Y h (a|⟨s,r,rfl⟩)
  · rw [useAt];exact fun _ v _ => h v _ a
  apply (rootFalse _ _ _).mpr
  intro g
  classical
  let i : Tip := (0,!decide (s 0))
  have b : ¬ bit s i := by by_cases c : s 0 <;> simp [bit,i,c]
  have u := (look _ _ _ _).mp g (key i) (keyOK _) ⟨_,rfl⟩
  change arr forest (arr forest (key i) laterOnly.thenAt)
    (arr forest (arr forest (key i) (rightChoice s))
    (arr forest (ChoiceUnions.payload (policy p) (key i)) (rightChoice s))) none maps at u
  rw [maps,useAt] at u
  have v := u none (here _) (by rw [useAt]; exact fun _ _ _ => trivial)
  rw [useAt] at v
  have w := v none (here _) ((access _ _).mpr b)
  rw [omitArg,skip,arr,Slot.left,Slot.right] at w
  exact w none (here _) (fitsEmpty _)

theorem readyInput (p) : (layer p laterOnly).now input := by
  refine ⟨topInput p,?_⟩
  intro L X a b
  rw [input,need,require,Slot.left] at b
  rw [keyTwo.only a b]
  exact ⟨fun _ _ _ => trivial,fun _ => trivial⟩

def funV (p : Pair) (U : View) := allV p (fun X => implies (implies (layer p X) (implies U X)) X)

theorem expandF (p t σ) : see p (F t) σ = funV p (see p t σ) := by
  unfold F
  simp only [poly,arrow,atH,a,atom,front,under]
  rfl

theorem startOld (p t) : ChoiceUnions.test (policy p) (F t) none sample ↔ separate p := by
  rw [ChoiceUnions.test,NestedChoices.expand]
  exact detect _ _

theorem startNow (p t) : sees p (F t) sample ↔ separate p := by
  have h : Live (see p (F t) emptyV) := atStar baseOK _ _
  constructor
  · exact fun v => (startOld p t).mp (h.2 _ v)
  intro v
  have u := (startOld p t).mpr v
  change (see p (F t) emptyV).now _
  rw [← isOld,expandF] at u
  rw [expandF]
  refine ⟨u,?_⟩
  intro L Y g l
  rw [sample,need,require,Slot.left] at l
  rw [atOne g l,sample,need,require,Slot.right,use,ask]
  refine ⟨fun _ _ _ => trivial,?_⟩
  rw [Slot.left,fitsOne]
  intro b
  have k := b.2 (by rw [use,ask,Slot.left,fitsOne];exact readyInput p)
  rw [use,ask,Slot.right,omitArg,skip] at k
  exact k.2 (by rw [Slot.left];exact fitsEmpty _)

end F17.EarlierChoice
