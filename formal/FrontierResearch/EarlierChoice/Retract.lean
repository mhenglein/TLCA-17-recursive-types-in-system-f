import FrontierResearch.EarlierChoice.Target

/-! A syntactic control. The Church fold is a retract of the Mendler iterator on an open variable. This transfers the star test in the needed direction. -/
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

open Tm
open FiniteSpecialisation.Relative (b)
open FiniteSpecialisation.Check (sound norm)
open LimitChoices.Iteration (ok)
open FamilyPrices.Fold (liftH)

def toM := lam Jty (gen (lam alg (app (inst (var 1) a)
  (app (inst (var 0) a) (lam a (var 0))))))
def toJ := lam M (gen (lam (.arr (T a) a) (app (inst (var 1) a)
  (gen (lam (.arr a b) (lam (T a) (app (var 2)
    (app (app (liftH a b) (var 1)) (var 0)))))))))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem splitJM : Embeds 0 Jty M toM toJ := by
  refine ⟨BinderPrices.jOK,ok,sound rfl,sound rfl,?_⟩
  apply Conv.trans (norm 32 (app toJ (app toM (var 0)))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta (.arr (T a) a) (inst (var 0) a))
  apply Conv.lam
  refine Conv.app .refl ?_
  apply Conv.trans _ (Conv.eta (T a) (var 0))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta (RAlg b a) (inst (var 0) a))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta (.arr a (.var 2)) (inst (var 0) a))
  exact .lam _ (.app .refl (.eta a (var 0)))

theorem upSignal {s t e d z} (l : Embeds 0 s t e d) (h : StarSignal s z) :
    ∃ q, trace forest e d z q ∧ StarSignal t q := by
  obtain ⟨q,w⟩ := ExactResources.existsTrace forest l z
  exact ⟨q,w,fun p => (ChoiceUnions.through l w (policy p) none).symm.trans (h p)⟩

theorem atMendler :
    ∃ z, trace forest toM toJ ChoiceUnions.child z ∧ Boundary M z := by
  obtain ⟨z,u,g⟩ := upSignal splitJM ChoiceUnions.lower
  exact ⟨z,u,bound ok simpleM g⟩

end F17.EarlierChoice
