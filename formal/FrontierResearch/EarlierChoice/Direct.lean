import FrontierResearch.EarlierChoice.Gate

/-! At any carrier an H split moves one star observation to an earlier test that is invisible on the entire star. -/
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

open ChoiceUnions (y d use useAt)
variable {s : Ty} {z : Node} {e d' : Tm}

theorem checkNext (U : View) (o : Live U) (z) :
    (implies laterOnly U).now (use d z) ↔ U.thenAt none z := by
  constructor
  · intro h
    have w := h.1
    rw [useAt] at w
    exact w none (here _) trivial
  intro h
  refine ⟨?_,?_⟩
  · rw [useAt]
    exact fun i v _ => o.1 v z h
  rw [use,ask,Slot.left,fitsOne]
  exact fun v => False.elim v

theorem barred (p) : ¬(layer p laterOnly).now (gate 2 y) := by
  intro h
  have v := (openNow keyTwo _ _ _).mp h
  have b := v.2
  rw [use,ask,Slot.left,Slot.right,fitsOne] at b
  exact b trivial

theorem direct (o : StarSignal s z) : Hidden (T s) (gate 1 z) := by
  constructor
  · intro p
    rw [← isOld,atH]
    exact openLater keyOne _ _ _
  intro p
  change (see p (T s) emptyV).now _ ↔ _
  rw [atH,openNow keyOne,checkNext _ (atStar baseOK p s),isOld]
  exact o p

theorem gradient (u : Embeds 0 (T s) s e d') (v : StarSignal s z) :
    (∃ t, Hidden s t ∧ trace forest e d' (gate 1 z) t) ∧ ¬Simple s := by
  obtain ⟨t,w⟩ := ExactResources.existsTrace forest u (gate 1 z)
  have h := through (direct v) u.code u.decode w
  exact ⟨⟨t,h,w⟩,fun g => incompatible g h⟩

end F17.EarlierChoice
