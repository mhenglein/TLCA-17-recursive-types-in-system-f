import FrontierResearch.ChildRequests.Table

/-! The actual typed Church encoder fits the one-opening test at a type slot. The exclusion applies at every output including ones outside the previous construction. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm
open FiniteSpecialisation.Relative (a b T)
open TraceRelabeling (Jty)
open FamilyPrices.Fold (enc dec)
namespace Church

def g := lam (.arr a (.arr (.arr (T (.var 2)) (.var 2)) (.var 2)))
  (app (inst (var 1) a) (lam a (app (app (var 1) (var 0)) (var 3))))

def shape := gen (lam (.arr (T a) a)
  (app (var 0) (gen (lam (RAlg b a) (call .poly 2 a (.arr a Jty) g [.var 2])))))

theorem seen : Uses .poly 1 0 shape := by
  refine .gen (.lam (.app (.other (by decide)) (.gen (.lam (.read ?_ ?_ (by decide))))))
  · exact .lam (.app (.inst (.other (by decide)))
      (.lam (.app (.app (.other (by decide)) (.other (by decide))) (.other (by decide)))))
  intro _ _ _ e
  cases e

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem check : limited .poly 1 enc := by
  have a := (FiniteSpecialisation.Check.norm 30 shape).property
  have b := (FiniteSpecialisation.Check.norm 30 (app enc (var 0))).property
  exact Uses.convert seen (a.trans b.symm)

theorem cannot {d : Tm} : ¬Embeds 0 (T Jty) Jty enc d :=
  fun h => noSplit h (s := .poly) (W := forest) ⟨(0 : Nat),leaf 0,leaf 1⟩ 1 check

theorem also {k} (n : 2 ≤ k) (t : Trial W .poly) (q) :
    table W enc q (single (t.first k)) → table W enc q (single (t.second k)) :=
  replace FamilyPrices.Fold.typed.1.bound check t n q

end Church

end F17.ChildRequests
