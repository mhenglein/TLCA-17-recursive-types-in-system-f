import FrontierResearch.EarlierChoice.Entry

/-! Each table output fixes the input bag. Even a program with no left inverse can give every input a private output. -/
namespace F17.EarlierChoice

open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
open Tm

theorem exclusive {s r} (hs : s.ok 0) (hr : Has 0 [] r (.arr (box s) s))
    (W : Web) {q : W.D} {l k}
    (u : table W (store s r) q l) (v : table W (store s r) q k) : l = k := by
  obtain ⟨i,b,rfl,_⟩ := (entry hs hr _ _ _).mp u
  obtain ⟨j,c,h,_⟩ := (entry hs hr _ _ _).mp v
  have e := congrArg (fun t => W.tm.arg (W.ty.result t)) h
  simp only [ChildRequests.Pack.record,require,ask,Slot.right,Slot.left] at e
  have w := congrArg (fun t => W.tm.arg (W.tm.result (W.ty.result t)))
    (ExactResources.singleEq e)
  simpa only [Slot.right,Slot.left] using w

theorem allInputs {s r} (hs : s.ok 0) (hr : Has 0 [] r (.arr (box s) s))
    (W : Web) (p : W.D) :
    ∃ q, ∀ l, table W (store s r) q l ↔ l = single p := by
  let q := ChildRequests.Pack.record W 0 (single p) p
  have e : table W (store s r) q (single p) :=
    (entry hs hr _ _ _).mpr ⟨0,p,rfl,rfl⟩
  exact ⟨q,fun l => ⟨fun v => exclusive hs hr W v e,by rintro rfl; exact e⟩⟩

end F17.EarlierChoice
