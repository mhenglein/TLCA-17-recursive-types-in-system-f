import FrontierResearch.ChildRequests.Port

/-! An arbitrary number of uses of each partially applied first map share the value supplied to its leading slot. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm
def opened (W : Web) (J : Slot A W.D) (x : Value A R) :=
  absV W.tm (ap J
    (ap W.tm (liftV W.D (fresh W.D R)) (fresh W.D (R × Bag W.D)))
    (liftV W.D (liftV W.D x)))

theorem openedEq (W : Web) (J : Slot A W.D) (x : Value A R) :
    opened W J x = port W J x := by
  funext t c
  apply propext
  rcases c with ⟨r,l⟩
  have h (b : Bag A) (p : (R × Bag W.D) × Bag W.D) :
      supply (liftV W.D (liftV W.D x)) b p ↔ supply x b p.1.1 ∧ p.1.2 = 0 ∧ p.2 = 0 := by
    rw [← ExactResources.inc,ExactResources.sendSupply]
    constructor
    · rintro ⟨_,z,rfl⟩
      rw [← ExactResources.inc,ExactResources.sendSupply] at z
      obtain ⟨_,o,rfl⟩ := z
      exact ⟨o,rfl,rfl⟩
    rcases p with ⟨⟨i,a⟩,c⟩
    rintro ⟨e,u,y⟩
    change a = 0 at u
    change c = 0 at y
    subst a c
    refine ⟨(i,0),?_,rfl⟩
    rw [← ExactResources.inc,ExactResources.sendSupply]
    exact ⟨i,e,rfl⟩
  change ap J _ _ _ _ ↔ _
  constructor
  · rintro ⟨k,_,⟨⟨r',a⟩,b⟩,⟨u,⟨i,m⟩,j,⟨w,y⟩,f,rfl⟩,d,o⟩
    rw [h] at d
    obtain ⟨t',ea,eb⟩ := d
    change a = 0 at ea
    change b = 0 at eb
    change m = 0 at y
    change i = (0,single (W.tm.code u (J.code k (W.tm.result t)))) at w
    rw [freshCost] at f
    subst a b m i j
    obtain ⟨e,v⟩ := Prod.mk.inj o
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    change 0+0+r' = r at e1
    change single _ + 0 + 0 = l at e2
    change 0+u+0 = W.tm.arg t at v
    simp only [addZero,zeroAdd] at e1 e2 v
    subst r' l u
    exact ⟨_,t',rfl⟩
  rintro ⟨k,g,e⟩
  let u := W.tm.arg t
  let m := single (W.tm.code u (J.code k (W.tm.result t)))
  refine ⟨k,((0,m),u),((r,0),0),⟨u,((0,m),0),((0,0),u),⟨rfl,rfl⟩,
    (freshCost _ _).mpr rfl,Prod.ext (addZero _) (zeroAdd _)⟩,
    (h _ _).mpr ⟨g,rfl,rfl⟩,Prod.ext (Prod.ext (zeroAdd _) ?_) (addZero _)⟩
  exact (addZero _).trans e.symm

end F17.ChildRequests
