import FrontierResearch.PartialSelection.Sign

/-! One positive charge is required off the result path even for a split. The smaller escaping type cannot supply it. -/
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
open ChargedTests (amount standard bill zeros market freeRates)
open ExactResources (weightOne weightZero)
noncomputable def token := need 1 (omitArg y)

theorem clean (t) : ChargedTests.guarded forest (box t) token := by
  simp only [EarlierChoice.box,token,need,omitArg,require,skip,ChargedTests.guarded,
    forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,BinderPrices.emptyArg]
  exact ⟨ExactResources.singleNe _,fun _ h => False.elim h,trivial⟩

theorem unit (t) : amount rates (box t) (standard forest _) token = -1 := by
  simp only [amount,box,bill,standard,token,need,omitArg,require,skip,
    forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,weightOne,
    weightZero,a]
  split
  · rename_i h
    rw [TraceRelabeling.tySlot.left] at h
    exact False.elim (ExactResources.singleNe _ h)
  rfl

theorem enabled : EmptyPath.zeroLabel (market rates) := by
  refine ⟨⟨_,_,.inr ⟨rfl,rfl⟩,rfl⟩,?_⟩
  rintro _ _ (rfl|⟨rfl,rfl⟩) i h
  · exact False.elim h
  exact h

theorem required (v : Embeds 0 (F (box t)) t e d) :
    ∃ q, EmptyPath.emptyPath q ∧ rigid forest t q ∧ amount rates t (standard forest t) q = -1 := by
  have k := ChargedTests.basic (clean t) (LimitedOffers.okBox v.target)
  obtain ⟨q,h⟩ := ExactResources.existsTrace forest v (EmptyPath.N token)
  have a := ChargedTests.forces v h (EmptyPath.retains k)
  have b := (ChargedTests.price k rates (standard forest _) (-1)).mpr (unit t).symm
  have p := (EmptyPath.value _ enabled (box t) token (-1)).mpr b
  exact ⟨q,EmptyPath.raw h,a,((ChargedTests.price a rates (standard forest _) _).mp
    ((ChargedTests.transport v h _ _).mp p)).symm⟩

theorem needsPositive (v : Embeds 0 (F (box t)) t e d) : ¬alongResult t := by
  intro shape
  obtain ⟨q,a,_,c⟩ := required v
  have h := nonneg shape a q .start
  rw [c] at h
  omega

theorem noRecovery : ¬ Embeds 0 (F (box carrier)) carrier e d :=
  fun v => needsPositive v onlyResult

theorem noRecursion (hc : Has 0 [] e (.arr (Body.D carrier) carrier))
    (hr : Has 0 [] d (Interaction.recursion carrier (Body.D a))) :
    ¬ Algebra.Law carrier e d :=
  fun u => noRecovery (Body.split ok hc hr u)

end F17.PartialSelection
