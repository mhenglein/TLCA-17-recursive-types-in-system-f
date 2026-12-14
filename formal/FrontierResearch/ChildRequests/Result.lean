import FrontierResearch.ChildRequests.Test

/-! The full open computation must distinguish all groupings in every web. The typed package passes the grouping examples but fails at a nested child. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open FiniteSpecialisation.Relative (a T)
open ArbitraryCarrier (iterator iterLaw)

theorem required {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (hr : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    let d := CarrierAmplification.Full.decode t r
    (∀ (W : Web) s (u : Trial W s) k,
      ∃ q, trace W e d (u.first k) q ∧ ¬table W e q (single (u.second k))) ∧
    ∀ s n, ¬limited s n e := by
  have h := CarrierAmplification.Full.split o c hr law
  refine ⟨fun _ _ => necessary h,?_⟩
  rintro (_|_) n
  · exact noSplit h (s := .term) (W := forest) ⟨leaf 0,leaf 1,leaf 2⟩ n
  exact noSplit h (s := .poly) (W := forest) ⟨(0 : Nat),leaf 1,leaf 2⟩ n

namespace Pack

theorem unlimited (s : Mode) (n : Nat) : ¬limited s n enc := by
  intro v
  have h (u : Trial forest s) : False := by
    obtain ⟨q,b⟩ := allInputs forest (u.first (n+2))
    have w := replace typed.2.2.2.1.bound v u (k := n+2) (by omega) q ((b _).mpr rfl)
    exact u.diff _ (ExactResources.singleEq ((b _).mp w))
  cases s
  · exact h ⟨leaf 0,leaf 1,leaf 2⟩
  exact h ⟨(0 : Nat),leaf 1,leaf 2⟩

theorem control :
    N.ok 0 ∧ Has 0 [] enc (.arr (T N) N) ∧ Has 0 [] dec (.arr N (T N)) ∧
    Has 0 [] iter (iterator N (T a)) ∧ iterLaw N enc iter ∧
    (∀ (W : Web) p, ∃ q, ∀ l, table W enc q l ↔ l = single p) ∧
    (∀ s n, ¬limited s n enc) ∧
    (∀ (W : Web) (i : W.L) (z y : W.D) k,
      let u : Trial W .poly := ⟨i,skip W z,y⟩
      recovered W (u.first k) ∧ recovered W (u.second k)) ∧
    ∀ d, ¬Embeds 0 (T N) N enc d :=
  ⟨typed.1,typed.2.2.2.1,typed.2.2.2.2.1,typed.2.2.2.2.2,law,
    allInputs,unlimited,both,fun _ => noDecoder⟩

end Pack

end F17.ChildRequests
