import FrontierResearch.PartialSelection.Join

/-! The same sum requests preserve each possible cost. The unused argument contributes no cost. -/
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

open scoped ChargedTests
open ChargedTests (test market freeRates)
open TraceRelabeling (priceAt priceSkip priceAsk)
open EmptyPath (emptyChoice)

noncomputable abbrev free := market (freeRates forest)

theorem priceEcho (s z i) :
    (∀ P : Value Node Int, ∀ j, (∀ k, test free s z k → P y (j+k)) → P y (i+j)) ↔
    test free s z i := by
  constructor
  · intro h
    simpa only [Int.add_zero] using h (fun _ => test free s z) 0
      (fun k u => by rwa [Int.zero_add])
  intro h P j u
  rw [Int.add_comm]
  exact u i h

theorem priceLeft (s t z i) : test free (eitherT s t) (left z) i ↔ test free s z i := by
  unfold test eitherT left use omitArg
  have e (P : Value Node Int) := ChargedTests.weak free s 0 P (ExactResources.empty Node Int)
  simp only [priceAt,priceAsk,priceSkip,e]
  rw [emptyChoice]
  exact priceEcho s z i

theorem priceRight (s t z i) : test free (eitherT s t) (right z) i ↔ test free t z i := by
  unfold test eitherT right use omitArg
  have e (P : Value Node Int) := ChargedTests.weak free t 0 P (ExactResources.empty Node Int)
  simp only [priceAt,priceAsk,priceSkip,e]
  rw [emptyChoice]
  exact priceEcho t z i

theorem leftGap (t : Ty) (h : Leap A s z) : Leap A (eitherT s t) (left z) := by
  have b (m) : sees A m (eitherT s t) (left z) ↔ sees A m s z := by
    rw [sees,form]
    exact readLeft (up A m s)
  exact ⟨fun i => (priceLeft _ _ _ i).trans (h.1 i),
    (b 4).mpr h.2.1,(b 5).mpr h.2.2.1,fun g => h.2.2.2 ((b 0).mp g)⟩

theorem rightGap (s : Ty) (h : Leap A t z) : Leap A (eitherT s t) (right z) := by
  have b (m) : sees A m (eitherT s t) (right z) ↔ sees A m t z := by
    rw [sees,form]
    exact readRight (up A m t)
  exact ⟨fun i => (priceRight _ _ _ i).trans (h.1 i),
    (b 4).mpr h.2.1,(b 5).mpr h.2.2.1,fun g => h.2.2.2 ((b 0).mp g)⟩

end F17.PartialSelection
