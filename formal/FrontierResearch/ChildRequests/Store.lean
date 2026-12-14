import FrontierResearch.ChildRequests.Package

/-! The output has the whole H input in one handler slot. At any table entry this slot is exactly the encoder's input multiset. -/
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

def record (W : Web) (j l b) :=
  require W 0 (ask W (require W 0 (W.tm.code j (W.tm.code l b))) b)

theorem closeProj (W : Web) (ξ : Env W.L R) (ρ : Env W.D R) :
    val W project (shift W.D (push (shift W.D ξ))) (push (shift W.L (push ρ))) =
      liftV W.D (liftV W.L (liftV W.D (val W project ξ ρ))) := by
  have a : project.liftAt 0 = project := rfl
  have b : project.liftTy 0 = project := rfl
  unfold push front
  rw [← a,ExactResources.upTm,a,ExactResources.shifted,
    ← b,ExactResources.upTy,b,ExactResources.shifted,
    ← a,ExactResources.upTm,a,ExactResources.shifted]

theorem lifting (x : Value A R) (k) (c : R × Bag B) :
    supply (liftV B x) k c ↔ supply x k c.1 ∧ c.2 = 0 := by
  rw [← ExactResources.inc,ExactResources.sendSupply]
  rcases c with ⟨i,j⟩
  constructor
  · rintro ⟨t,v,e⟩
    change (t,(0 : Bag B)) = (i,j) at e
    cases e
    exact ⟨v,rfl⟩
  rintro ⟨v,e⟩
  change j = 0 at e
  exact ⟨i,v,Prod.ext rfl e.symm⟩

theorem entry (W : Web) (q : W.D) (l) :
    table W enc q l ↔ ∃ j b, q = record W j l b ∧ supply (raw W project) j 0 := by
  rw [table,raw,enc,val,unroll,val,val,val,val,val,val,closeProj,val]
  change ap W.tm (ap W.tm (ap W.ty (fresh _ _) (noneV _ _))
    (liftV _ (liftV _ (liftV _ (raw W project))))) (liftV _ (liftV _ (fresh _ _)))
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
  rintro ⟨j,b,rfl,v⟩
  simp only [record,require,ask,Slot.left,Slot.right]
  let C := single (W.ty.code 0 (W.tm.code j (W.tm.code l b)))
  refine ⟨l,(((0,0),0),C),(((0,l),0),0),?_,?_,
      Prod.ext (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (addZero _)) (addZero _)⟩
  · exact ⟨j,(((0,0),0),C),0,⟨0,_,0,rfl,rfl,addZero _⟩,
      by simp only [lifting]; exact ⟨⟨⟨v,rfl⟩,rfl⟩,rfl⟩,addZero _⟩
  simp only [lifting,freshCost]
  repeat' first | constructor | rfl

end Pack

end F17.ChildRequests
