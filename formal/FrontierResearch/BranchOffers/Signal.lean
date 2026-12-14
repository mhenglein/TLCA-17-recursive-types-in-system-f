import FrontierResearch.BranchOffers.Star

/-! Extra options leave the two related choices and the single-tip comparison unchanged. The open J retraction supplies one rigid M token for all stars. -/
namespace F17.BranchOffers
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
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)
variable {p q : Pair} {R : Type} [Cost R]

open ChoiceUnions (input child fold maps question rightChoice leftChoice bit forceBit
  markedOK markedY handler layer rootAt omittedAt atTipOf skippedAt access rootFalse
  payload unfoldJ)
open ChargedTests (guarded rigid)

theorem perBit (p s t i) :
    arr forest (arr forest (key i) (leftChoice s))
      (arr forest (arr forest (key i) (rightChoice t))
        (arr forest (payload (star p) (key i)) (rightChoice t))) none maps ↔
      (bit s i → bit t i) := by
  unfold maps leftChoice rightChoice
  rw [rootAt _ _ _ _ (atTipOf _ _ (omittedAt _ _ (markedY _))),
    rootAt _ _ _ _ (omittedAt _ _ (markedY _)),skippedAt _ _ _ (markedOK _),
    access,access]
  exact ⟨fun h a => Classical.byContradiction (fun v => h a v),fun h a v => v (h a)⟩

theorem compare (p s t) :
    handler (star p) (leftChoice s) (rightChoice t) none question ↔ s = t := by
  rw [handler,question,consult _ _ (by decide),← forceBit]
  refine ⟨fun h i => (perBit p s t i).mp (h _ (keyOK _) ⟨i,rfl⟩),?_⟩
  rintro h X _ ⟨i,rfl⟩
  exact (perBit p s t i).mpr (h i)

theorem atLeft (p s) : layer (star p) (leftChoice s) none input ↔ ¬ p.2 s := by
  rw [layer,input,consult _ _ (by decide)]
  constructor
  · intro h g
    have u := h (rightChoice s) (markedOK _) (.inr ⟨s,g,rfl⟩)
    exact (rootFalse _ _ _).mp u ((compare p s s).mpr rfl)
  rintro h X m (a|⟨t,e,rfl⟩)
  · rw [useAt];exact fun _ v _ => m v _ a
  apply (rootFalse _ _ _).mpr
  intro u
  exact h ((compare p s t).mp u ▸ e)

theorem readJ (p) : test (star p) Jty none child ↔ separate p := by
  have f (s) :
      arr forest (arr forest (layer (star p) (leftChoice s)) (leftChoice s))
        (leftChoice s) none (use fold y) ↔ ¬ p.2 s := by
    unfold fold leftChoice
    rw [rootFalse,rootFalse]
    exact Classical.not_not.trans (atLeft p s)
  rw [unfoldJ,child,consult _ _ (by decide)]
  constructor
  · exact fun h s a => (f s).mp (h _ (markedOK _) (.inr ⟨s,a,rfl⟩))
  rintro h X k (a|⟨s,o,rfl⟩)
  · rw [useAt];exact fun _ v _ => k v _ a
  exact (f s).mpr (h s o)

theorem guardedJ : guarded forest Jty child := by
  simp only [Jty,T,RAlg,a,TraceRelabeling.Y,child,fold,input,question,maps,use,need,omitArg,
    guarded,require,ask,skip,forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,PairedTraces.atOne,
    BinderPrices.emptyArg,Ty.liftAt,forall_eq,forall_const,implies_true,true_and,and_true,
    false_implies]
  exact ⟨ExactResources.singleNe _,ExactResources.singleNe _,ExactResources.singleNe _⟩

def Signal (s : Ty) (z : Node) :=
  rigid forest s z ∧ ∀ p, test (star p) s none z ↔ separate p

theorem atM : ∃ z, Signal M z := by
  have h := EarlierChoice.splitJM
  obtain ⟨q,v⟩ := ExactResources.existsTrace forest h child
  exact ⟨q,ChargedTests.forces h v (ChargedTests.basic guardedJ h.1),fun p =>
    (ChoiceUnions.through h v (star p) none).symm.trans (readJ p)⟩

end F17.BranchOffers
