import FrontierResearch.BranchOffers.Copy

/-! Even with a working H iterator on the Mendler package, no two programs can give an open H or F split there. The same exclusion holds throughout the interval from J to M. -/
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

open ChargedTests (rigid)
open EarlierChoice (box)
open LimitedOffers (Excluded NoLaw)
open NestedChoices (F)
open ChildRequests.Pack (N enc iter)
open ArbitraryCarrier (iterator iterLaw)
variable {s t : Ty} {z : Node} {e r f g : Tm}

theorem lowerStable (v : Embeds 0 s t e r) (h : Stable t) : Stable s := by
  intro m
  refine ⟨?_,fun _ => same _ _⟩
  intro x u
  obtain ⟨q,k⟩ := ExactResources.existsTrace forest v x
  exact (traceAt v k 0).mpr ((h m).1 _ ((traceAt v k m).mp u))

theorem fromJ (v : Embeds 0 Jty s e r) : ∃ z, Signal s z := by
  obtain ⟨q,k⟩ := ExactResources.existsTrace forest v ChoiceUnions.child
  exact ⟨q,ChargedTests.forces v k (ChargedTests.basic guardedJ v.source),fun p =>
    (ChoiceUnions.through v k (star p) none).symm.trans (readJ p)⟩

theorem notStable (o : s.ok 0) (u : Signal s z) : ¬ Stable (box s) := by
  have b := separateAt o u
  exact fun h => b.2.2 ((h 4).1 _ b.1)

theorem noBelow (v : Embeds 0 Jty s e r) (h : Stable t) : ¬Embeds 0 (box s) t f g := by
  obtain ⟨_,a⟩ := fromJ v
  exact fun u => notStable v.target a (lowerStable u h)

theorem impossible (o : s.ok 0) (u : Signal s z) (h : Stable s) : ¬ Copies (box s) := by
  intro v
  obtain ⟨q,b,k,l⟩ := v _ (rigidFork o u)
  have c := separateAt o u
  exact blocked o h b k ⟨(l 4).mpr c.1,(l 5).mpr c.2.1,fun g => c.2.2 ((l 0).mp g)⟩

theorem exclusion (o : s.ok 0) (u : Signal s z) (h : Stable s) :
    Excluded (box s) ∧ NoLaw (box s) := by
  have k := impossible o u h
  have v : Excluded (box s) := fun _ _ =>
    ⟨fun a => k (copyH a),fun a => k (copyF a)⟩
  exact ⟨v,LimitedOffers.noLaw (LimitedOffers.okBox o) v⟩

theorem interval (v : Embeds 0 Jty s e r) (w : Embeds 0 s M f g) :
    Excluded (box s) ∧ NoLaw (box s) := by
  obtain ⟨_,a⟩ := fromJ v
  exact exclusion v.target a (lowerStable w stableM)

theorem mendler : Excluded N ∧ NoLaw N := by
  obtain ⟨_,a⟩ := atM
  exact exclusion LimitChoices.Iteration.ok a stableM

theorem result :
    N.ok 0 ∧ Has 0 [] enc (.arr (T N) N) ∧ Has 0 [] iter (iterator N (T a)) ∧
    iterLaw N enc iter ∧ Excluded N ∧ NoLaw N ∧ ∀ c d, ¬Embeds 0 N M c d := by
  have v := ChildRequests.Pack.typed
  exact ⟨v.1,v.2.2.2.1,v.2.2.2.2.2,ChildRequests.Pack.law,mendler.1,mendler.2,
    fun _ _ => noBelow EarlierChoice.splitJM stableM⟩

end F17.BranchOffers
