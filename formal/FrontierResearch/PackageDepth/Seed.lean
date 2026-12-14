import FrontierResearch.PackageDepth.Depth

/-! The positive body F(N(S)) supplies the initial observation even for a carrier outside the interval. -/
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

open BranchOffers (star consult atLeft)
open ChoiceUnions (test separate input leftChoice markedOK markedY rootFalse rootAt
  omittedAt skippedAt useAt question maps)
open NestedChoices (sample)
open ChargedTests (guarded)

theorem sampleAt (p t) : test (star p) (F t) none sample ↔ separate p := by
  let U := ChoiceUnions.interp (star p) t (ChoiceUnions.init forest)
  have v (s) : ChoiceUnions.arr forest (ChoiceUnions.arr forest
      (ChoiceUnions.layer (star p) (leftChoice s))
      (ChoiceUnions.arr forest U (leftChoice s))) (leftChoice s) none
      (use (use input (omitArg y)) y) ↔ ¬ p.2 s := by
    unfold leftChoice
    rw [rootFalse,rootAt _ _ _ _ (omittedAt _ _ (markedY _)),skippedAt _ _ _ (markedOK _)]
    exact Classical.not_not.trans (atLeft p s)
  have atBody : test (star p) (F t) = ChoiceUnions.allT (star p) (fun P => ChoiceUnions.arr forest
    (ChoiceUnions.arr forest (ChoiceUnions.layer (star p) P) (ChoiceUnions.arr forest U P)) P)
      := by
    unfold test F
    simp only [ChoiceUnions.interp,ChoiceUnions.weak,ChoiceUnions.unfoldT]
    rfl
  rw [atBody]
  rw [sample,consult _ _ (by decide)]
  constructor
  · exact fun h s a => (v s).mp (h _ (markedOK _) (.inr ⟨s,a,rfl⟩))
  rintro h P m (a|⟨s,o,rfl⟩)
  · rw [useAt];exact fun _ j _ => m j _ a
  exact (v s).mpr (h s o)

theorem clean (t) : guarded forest (F t) sample := by
  simp only [F,T,RAlg,a,sample,input,question,maps,use,need,omitArg,guarded,require,ask,
    skip,forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,PairedTraces.atOne,
    BinderPrices.emptyArg,Ty.liftAt,forall_eq,forall_const,implies_true,true_and,and_true,
    false_implies]
  exact ⟨ExactResources.singleNe _,ExactResources.singleNe _,ExactResources.singleNe _⟩

theorem startF (v : Embeds 0 (F t) s e d) : ∃ z, BranchOffers.Signal s z := by
  obtain ⟨q,k⟩ := ExactResources.existsTrace forest v sample
  exact ⟨q,ChargedTests.forces v k (ChargedTests.basic (clean t) v.source),fun p =>
    (ChoiceUnions.through v k (star p) none).symm.trans (sampleAt p t)⟩

end F17.PackageDepth
