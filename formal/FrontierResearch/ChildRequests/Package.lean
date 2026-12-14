import FrontierResearch.ChildRequests.Church
import FrontierResearch.LimitChoices.Iteration

/-! An independent hidden argument at every child. In the handler, the first map returns the standard iterator carrier, while the answer stays abstract. -/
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
open FiniteSpecialisation.Check (norm sound)
open LimitChoices.Iteration (M alg)
open ArbitraryCarrier (iterator iterLaw)
open FamilyPrices.Fold (liftH fires action)
namespace Pack

def block := Ty.all (.arr (.arr a M) (.arr (T a) b))
def N := Ty.all (.arr block a)

-- Under the binders for X and A the variable g has term index 2.
def projectStep := gen (lam (.arr a M) (lam (T a)
  (app (app (inst (var 2) a)
    (lam a (app (inst (app (var 2) (var 0)) b) (var 3)))) (var 0))))
def project := lam N (gen (lam alg (app (inst (var 1) a) projectStep)))
def enc := lam (T N) (gen (lam block
  (app (app (inst (var 0) N) project) (var 1))))
def iter := gen (lam alg (lam N (app (inst (app project (var 0)) a) (var 1))))

def ignore := gen (lam (.arr a b) (lam (.arr a (.var 2)) (lam (P a)
  (app (var 1) (app (inst (var 0) I) ident)))))
def forget := gen (lam (.arr a b) (lam (T a) (app (inst (var 0) b) ignore)))
def inject := lam M (gen (lam block (app (inst (var 1) a) forget)))
def restore := lam a (app inject (app (var 1) (var 0)))
def unpack := gen (lam (.arr a M) (app (liftH a N) restore))
def dec := lam N (app (inst (var 0) (T N)) unpack)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem typed :
    N.ok 0 ∧ Has 0 [] project (.arr N M) ∧ Has 0 [] inject (.arr M N) ∧
    Has 0 [] enc (.arr (T N) N) ∧ Has 0 [] dec (.arr N (T N)) ∧
    Has 0 [] iter (iterator N (T a)) :=
  ⟨FiniteSpecialisation.Check.ok rfl,sound rfl,sound rfl,sound rfl,sound rfl,sound rfl⟩

theorem law : iterLaw N enc iter := by
  apply Conv.trans (norm 24 _).property
  apply Conv.symm
  apply (norm 24 _).property

end Pack

end F17.ChildRequests
