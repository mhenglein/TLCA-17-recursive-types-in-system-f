import FrontierResearch.EarlierChoice.Box

/-! The full table, including all multiplicities of demands for the stored map. -/
namespace F17.EarlierChoice

open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
open Tm
open F17.Stream (still typeFree)
open F17.ChildRequests.Pack (lifting)

theorem entry {s r} (_hs : s.ok 0) (hr : Has 0 [] r (.arr (box s) s))
    (W : Web) (q : W.D) (l) :
    table W (store s r) q l ↔
      ∃ j b, q = ChildRequests.Pack.record W j l b ∧ supply (raw W r) j 0 := by
  have closeR (ξ : Env W.L (Bag W.D)) (ρ : Env W.D (Bag W.D)) :
      val W r (shift W.D (push (shift W.D ξ)))
          (push (shift W.L (push ρ))) =
        liftV W.D (liftV W.L (liftV W.D (val W r ξ ρ))) := by
    have a : r.liftAt 0 = r := still hr 0
    have b : r.liftTy 0 = r := (typeFree hr).1
    unfold push front
    rw [← a,ExactResources.upTm,a,ExactResources.shifted,
      ← b,ExactResources.upTy,b,ExactResources.shifted,
      ← a,ExactResources.upTm,a,ExactResources.shifted]
  rw [table,raw,store,val,unroll,val,val,val,val,val]
  rw [closeR]
  change ap W.tm (ap W.tm (ap W.ty (fresh _ _) (noneV _ _))
    (liftV _ (liftV _ (liftV _ (raw W r))))) (liftV _ (liftV _ (fresh _ _)))
      (W.tm.result (W.ty.result q)) (((0,l),W.ty.arg q),W.tm.arg (W.ty.result q)) ↔ _
  constructor
  · rintro ⟨l',_,⟨⟨f,g⟩,i⟩,⟨j,_,⟨⟨⟨a,r⟩,b⟩,c⟩,⟨k,_,u,e,h,rfl⟩,d,rfl⟩,v,t⟩
    simp only [lifting,freshCost] at v d
    obtain ⟨⟨⟨s,rfl⟩,rfl⟩,rfl⟩ := d
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := v
    have o : k = 0 := by
      have m := ExactResources.provides (P := nothing W.L) (fun _ _ y => y) h
      obtain ⟨w,rfl⟩ := listRep k
      rw [ExactResources.fitsAt] at m
      cases w with
      | nil => rfl
      | cons => exact False.elim (m _ List.mem_cons_self)
    subst k
    rw [zeroSupply] at h
    subst u
    unfold fresh at e
    subst_vars
    obtain ⟨tt,w⟩ := Prod.mk.inj t
    obtain ⟨u,o⟩ := Prod.mk.inj tt
    obtain ⟨x,y⟩ := Prod.mk.inj u
    let z := W.tm.result (W.ty.result q)
    change 0 + a + 0 = (0 : Bag W.D) at x
    change 0 + 0 + l' = l at y
    change 0 + 0 + 0 = W.ty.arg q at o
    change single (W.ty.code 0 (W.tm.code j (W.tm.code l' z))) + 0 + 0 =
      W.tm.arg (W.ty.result q) at w
    simp only [zeroAdd,addZero] at x y o w
    subst a l'
    refine ⟨j,z,?_,s⟩
    have h := W.tm.eta (W.ty.result q)
    rw [← w] at h
    have m := W.ty.eta q
    rw [←o,←h] at m
    exact m.symm
  · rintro ⟨j,b,rfl,v⟩
    simp only [ChildRequests.Pack.record,require,ask,Slot.right,Slot.left]
    let C := single (W.ty.code 0 (W.tm.code j (W.tm.code l b)))
    refine ⟨l,(((0,0),0),C),(((0,l),0),0),?_,?_,
        Prod.ext (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (addZero _)) (addZero _)⟩
    · exact ⟨j,(((0,0),0),C),0,⟨0,_,0,rfl,rfl,addZero _⟩,
        by simp only [lifting]; exact ⟨⟨⟨v,rfl⟩,rfl⟩,rfl⟩,addZero _⟩
    simp only [lifting,freshCost]
    repeat' first | constructor | rfl

end F17.EarlierChoice
