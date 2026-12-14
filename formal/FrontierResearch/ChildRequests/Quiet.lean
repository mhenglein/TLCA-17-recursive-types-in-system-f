import FrontierResearch.ChildRequests.Store

/-! Both changes of carrier preserve every type request when the child does not use its handler. -/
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

open FamilyTraces (sends makes)
open FamilyPrices.Fold (Event count returns H retH)

def quiet (W : Web) (x : W.D) := ∃ j z, x = require W j (skip W z)

theorem relay (σ τ : Ty) (f : Tm) {x : W.D} (v : quiet W x) :
    sends W (lam σ (gen (lam τ (app (inst (var 1) a) f)))) x x := by
  rintro S _ ξ ρ
  obtain ⟨j,z,rfl⟩ := v
  rw [val,ask,unroll,val,require,unroll,val,skip,unroll,val,val,val]
  let x := W.ty.code j (W.tm.code 0 z)
  refine ⟨0,(((0,single x),j),0),0,?_,rfl,addZero _⟩
  refine ⟨j,(((0,single x),0),0),(((0,0),j),0),⟨⟨rfl,rfl⟩,rfl⟩,?_,
    Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (addZero _)⟩
  change supply (liftV _ (fresh _ _)) _ _
  rw [lifting,freshCost]
  exact ⟨rfl,rfl⟩

def event (W : Web) : Event W :=
  fun x y k => quiet W x ∧ y = x ∧ k = single (ask W x x)

theorem undo (W : Web) : returns W (event W) (event W) (raw W project) := by
  rintro x y l ⟨v,e,rfl⟩
  subst y
  exact ⟨⟨v,rfl,rfl⟩,(oneSupply _ _ _).mpr (relay N alg projectStep v _ _ _)⟩

theorem forward (W : Web) (ξ : Env W.L R) (ρ : Env W.D R) :
    fires W (event W) (count W _) (val W restore (shift W.D (push ξ)) (push (shift W.L ρ))) := by
  rintro x y l ⟨v,e,rfl⟩
  subst y
  rw [restore,val,ask,unroll,val,val,val,val]
  refine makes (p := x) (i := 0) (j := ((0,single (ask W x x)),single x))
    (relay M block forget v _ _ _) ?_ (zeroAdd _)
  exact makes (p := x) (i := ((0,single (ask W x x)),0)) (j := ((0,0),single x))
    ⟨rfl,rfl⟩ rfl (Prod.ext (addZero _) (zeroAdd _))

theorem getBack {p : W.D} {k} (h : H W (event W) p p k) :
    table W dec p (single (record W k (single p) p)) := by
  rw [table,raw,dec,val,unroll,val,val,val]
  let q := record W k (single p) p
  let u := require W 0 (W.tm.code k (ask W p p))
  refine makes (p := u) (i := (0,single q)) (j := 0) ?_ ?_ (addZero _)
  · exact ⟨0,_,0,rfl,rfl,addZero _⟩
  rw [unpack,val,show u = require W 0 (W.tm.code k (ask W p p)) from rfl,require,unroll,val,unroll,val]
  exact action a N _ _ (forward W _ _) p p k h

end Pack

end F17.ChildRequests
