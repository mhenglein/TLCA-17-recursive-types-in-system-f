import FrontierResearch.EarlierChoice.Retract

/-! The two iterator controls, the open F consequence and the obstruction for arbitrary typed storage maps at the carrier of ChildRequests. -/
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

open ChildRequests.Pack (N project enc iter)
open ArbitraryCarrier (iterator iterLaw)
open ExactResources (Web)

theorem storage :
    N.ok 0 ∧ Has 0 [] enc (.arr (T N) N) ∧
    Has 0 [] iter (iterator N (T a)) ∧ iterLaw N enc iter ∧
    ∃ x : Node, ∀ r, Has 0 [] r (.arr N M) →
      Has 0 [] (store M r) (.arr (T N) N) ∧
      (∀ (W : Web) p, ∃ q, ∀ l, table W (store M r) q l ↔ l = single p) ∧
      (∀ d, Has 0 [] d (.arr N (T N)) → ∀ q, ¬trace forest (store M r) d x q) ∧
      ∀ g, Has 0 [] g (Interaction.recursion N (T a)) → ¬Algebra.Law N (store M r) g := by
  obtain ⟨z,_,h⟩ := atMendler
  have v := ChildRequests.Pack.typed
  exact ⟨v.1,v.2.2.2.1,v.2.2.2.2.2,ChildRequests.Pack.law,read (item z),fun r c =>
    ⟨(stored h.ok c).2,h.privateRows r c,fun _ k _ => h.lost _ _ _ c k,
      fun _ g => h.noLaw _ _ c g⟩⟩

theorem controls :
    Embeds 0 Jty M toM toJ ∧ (∃ z, Boundary Jty z) ∧ (∃ z, Boundary M z) ∧
    (∀ s, Hidden (NestedChoices.F (NestedChoices.F s)) (take NestedChoices.sample)) ∧
    ∀ {s e d}, Embeds 0 (NestedChoices.F s) s e d → Challenge s e d := by
  obtain ⟨z,_,h⟩ := atMendler
  exact ⟨splitJM,⟨_,atChurch⟩,⟨z,h⟩,doubleF,challenge⟩

end F17.EarlierChoice
