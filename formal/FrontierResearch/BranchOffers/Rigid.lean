import FrontierResearch.BranchOffers.Fork

/-! The inner signal may itself contain unrestricted quantifiers. Use its given rigidity under two weakenings. -/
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

open scoped ChargedTests
open ChargedTests (rigid market freeRates priced)
open EarlierChoice (box)
open FiniteSpecialisation.Relative (b)
open TraceRelabeling (priceAsk imp)
variable {s : Ty} {z : Node}

theorem guardSpot : ChargedTests.guarded forest (T a) spot := by
  simp only [T,RAlg,a,spot,pick,use,need,omitArg,ChargedTests.guarded,require,ask,skip,forest,
    TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,TraceRelabeling.tmSlot.left,
    TraceRelabeling.tmSlot.right,PairedTraces.atOne,BinderPrices.emptyArg,Ty.liftAt,
    forall_eq,forall_const,implies_true,true_and,and_true,false_implies]
  exact ⟨ExactResources.singleNe _,ExactResources.singleNe _⟩

private abbrev free := priced (freeRates forest).term
private abbrev env := front free (ExactResources.empty forest.D Int)

theorem armPrice (i) (o : s.ok 0) (u : rigid forest s z) (r) :
    ChargedTests.interp (market (freeRates forest)) (EarlierChoice.block s) env (arm i z) r ↔
      r = 0 := by
  have e (σ) : ChargedTests.interp (market (freeRates forest)) s (front free σ) =
      ChargedTests.interp (market (freeRates forest)) s σ := by
    simpa only [Stream.liftClosed o] using
      ChargedTests.weak (market (freeRates forest)) s 0 free σ
  have w : (T a).ok 1 := by simp [T,RAlg,P,a,Ty.ok,Ty.liftAt]
  have k := ChargedTests.simple guardSpot w (front free env) (by
    intro j h
    have : j = 0 := by omega
    subst j
    exact fun _ _ => Iff.rfl)
  unfold EarlierChoice.block arm need require
  rw [ChargedTests.fixed _ _ _ _ _ (by rw [Slot.left];exact ExactResources.singleNe _),
    Slot.right,Slot.left]
  unfold use
  simp only [priceAsk,imp,← show free = priced (freeRates forest).term from rfl,
    k,e]
  unfold env
  unfold rigid ChargedTests.test at u
  simp only [u,a,b,ChargedTests.interp,front,head,tail]
  simp [free,priced,freeRates]

theorem rigidFork (o : s.ok 0) (u : Signal s z) :
    rigid forest (box s) (fork z) := by
  intro r
  unfold ChargedTests.test box fork need require
  rw [ChargedTests.fixed _ _ _ _ _ (by rw [Slot.left];exact ExactResources.singleNe _),
    Slot.right,Slot.left]
  simp only [ChargedTests.interp,Slot.left,Slot.right,addSupply,oneSupply,show front (priced (freeRates forest).term)
    (ExactResources.empty forest.D Int) = env from rfl,armPrice _ o u.1]
  simp [a,ChargedTests.interp,env,free,front,head,priced,freeRates]

end F17.BranchOffers
