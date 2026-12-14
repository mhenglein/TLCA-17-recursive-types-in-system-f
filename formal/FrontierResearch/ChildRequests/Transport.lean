import FrontierResearch.ChildRequests.Observe

/-! All permitted uses preserve the one-way simulation, even under unrestricted repeated computation and open βη conversion. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm
variable {s : Mode} {t : Trial W s} {n i k : Nat} {b : Tm}

theorem byValue (W : Web) (ξ : Env W.L R) (ρ σ : Env W.D R) (v : Parameter s)
    (h : ∀ x, depends s v = some x → Below (val W x ξ ρ) (val W x ξ σ)) :
    Below (value W ξ ρ s v) (value W ξ σ s v) := by
  cases s
  · exact h v rfl
  exact fun _ _ => id

theorem transport (u : Uses s n i b) (hk : n < k)
    (ξ : Env W.L R) {ρ σ : Env W.D R} {r} (v : Pair W t k i r ρ σ) :
    Below (val W b ξ ρ) (val W b ξ σ) := by
  induction u generalizing R r with
  | other u => exact v.other _ u
  | app _ _ f x => exact apBelow W.tm (f ξ v) (x ξ v)
  | inst _ f => exact apBelow W.ty (f ξ v) (fun _ _ => id)
  | lam _ g => exact fun b r => g _ v.under _ _
  | gen _ g => exact fun b r => g _ v.types _ _
  | convert _ c g => rw [← ExactResources.sound W ξ ρ c,← ExactResources.sound W ξ σ c];exact g ξ v
  | read _ _ z a h =>
    apply move v ξ _ _ _ _ (Nat.lt_of_le_of_lt z hk)
    apply runBelow (up (a _ v.types))
    intro w e
    exact portBelow _ _ (byValue _ _ _ _ w (fun x l => h w e x l _ v.types))

def limited (s : Mode) (n : Nat) (e : Tm) := Uses s n 0 (.app e (.var 0))

end F17.ChildRequests
