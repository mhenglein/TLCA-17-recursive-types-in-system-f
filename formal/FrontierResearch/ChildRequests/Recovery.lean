import FrontierResearch.ChildRequests.Quiet

/-! Exact singleton traces for both distributions and any number of children, with arbitrary type demands on each quiet child. -/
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

open FamilyPrices.Fold (H C Many retH)
open ExactResources (fits fitsAt)

theorem exclusive {q : W.D} {l k}
    (u : table W enc q l) (v : table W enc q k) : l = k := by
  obtain ⟨i,b,rfl,_⟩ := (entry _ _ _).mp u
  obtain ⟨j,c,h,_⟩ := (entry _ _ _).mp v
  have e := congrArg (fun t => W.tm.arg (W.ty.result t)) h
  simp only [record,require,ask,Slot.right,Slot.left] at e
  have w := congrArg (fun t => W.tm.arg (W.tm.result (W.ty.result t)))
    (ExactResources.singleEq e)
  simpa only [Slot.right,Slot.left] using w

theorem allInputs (W : Web) (p : W.D) :
    ∃ q, ∀ l, table W enc q l ↔ l = single p := by
  let q := record W 0 (single p) p
  have e : table W enc q (single p) := (entry _ _ _).mpr ⟨0,p,rfl,rfl⟩
  exact ⟨q,fun l => ⟨fun v => exclusive v e,by rintro rfl; exact e⟩⟩

def recovered (W : Web) (p : W.D) :=
  ∃ q, trace W enc dec p q ∧ ∀ l, table W enc q l ↔ l = single p

theorem recover {p : W.D} {k} (h : H W (event W) p p k) : recovered W p := by
  let q := record W k (single p) p
  have e : table W enc q (single p) :=
    (entry _ _ _).mpr ⟨k,p,rfl,(retH (undo W) p p k h).2⟩
  exact ⟨q,⟨e,0,by rw [addZero]; exact getBack h,rfl⟩,
    fun l => ⟨fun v => exclusive v e,by rintro rfl; exact e⟩⟩

def calm (W : Web) (x : W.D) := quiet W (W.tm.result x)

theorem rows {l} (u : fits (calm W) l) : ∃ k, Many W (C W (event W)) l l k := by
  obtain ⟨t,rfl⟩ := listRep l
  rw [fitsAt] at u
  induction t with
  | nil => exact ⟨0,.nil⟩
  | cons x t ih =>
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp u
    obtain ⟨k,h⟩ := ih w
    have a : C W (event W) x x (single (ask W (W.tm.result x) (W.tm.result x))) := by
      have e : event W (W.tm.result x) (W.tm.result x)
          (single (ask W (W.tm.result x) (W.tm.result x))) := ⟨v,rfl,rfl⟩
      simpa only [Slot.eta] using C.move (W.tm.arg x) e
    rw [← ExactResources.consB]
    exact ⟨_,.cons a h⟩

theorem answer (z : W.D) {l} (v : fits (calm W) l) : recovered W (input W z l) := by
  obtain ⟨k,h⟩ := rows v
  have r := FamilyPrices.Fold.B.move 0 (FamilyPrices.Fold.D.move (skip W (skip W z)) h)
  have t := FamilyPrices.Fold.B.move 0 (FamilyPrices.Fold.D.move z (.cons r .nil))
  apply recover (k := k)
  simpa only [addZero,H,input,row,require,ask] using t

theorem both (W : Web) (i : W.L) (z y : W.D) (k) :
    let t : Trial W .poly := ⟨i,skip W z,y⟩
    recovered W (t.first k) ∧ recovered W (t.second k) := by
  intro t
  have h (j) : calm W (skip W (require W j (skip W z))) := by
    rw [calm,skip,Slot.right]
    exact ⟨_,_,rfl⟩
  have g (n) : fits (calm W) (copies t.key.main n) := by
    rw [asList,fitsAt]
    intro a v
    rw [(List.mem_replicate.mp v).2]
    exact h (single i)
  refine ⟨answer y (g k),answer y ?_⟩
  unfold change
  exact (addSupply _ _ _ _).mpr ⟨0,0,g _,(addSupply _ _ _ _).mpr
    ⟨0,0,(ExactResources.fitsOne _ _).mpr (h 0),
      (ExactResources.fitsOne _ _).mpr (h (single i + single i)),rfl⟩,rfl⟩

end Pack

end F17.ChildRequests
