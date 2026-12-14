import FrontierResearch.FamilyTraces.Exact

/-! These are raw terms only. A decoration maps each token to itself while spending a specified bag of requests at h. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open ExactResources (push shift unroll liftV fresh freshCost zeroSupply oneSupply addSupply
  listRep consB gather)
open ExactResources.Cost
open TraceRelabeling (ask skip require nextNode endAt flat flatOne flatAdd flatNil Jty)
open Tm
namespace Raw
variable {W : Web} {S : Type} [Cost S] {F H : Value W.D S} {D : W.D → Bag W.D}

def dom := lam I (lam I (lam I (app (var 1) (app (var 2) (var 0)))))
def cod := lam I (lam I (lam I (app (var 2) (app (var 1) (var 0)))))
def all := lam I (lam I (gen (app (var 1) (inst (var 0) (.var 0)))))

def initial (W : Web) (p : W.D) := single (ask W p p)
def left (W : Web) (D : W.D → Bag W.D) (p) := flat D (W.tm.arg p)
def right (W : Web) (D : W.D → Bag W.D) (p) := D (W.tm.result p)
def body (W : Web) (D : W.D → Bag W.D) (p) := D (W.ty.result p)

def decor (W : Web) (H F : Value W.D S) (D : W.D → Bag W.D) :=
  ∀ p r, supply H (D p) r → F (ask W p p) r

theorem start (W : Web) (H : Value W.D S) : decor W H H (initial W) :=
  fun _ _ a => (oneSupply _ _ _).mp a

theorem many (v : decor W H F D) (l : Bag W.D) (r : S)
    (a : supply H (flat D l) r) :
    supply (ap W.tm (liftV _ (liftV _ F)) (fresh W.D (S × Bag W.D))) l ((r,0),l) := by
  obtain ⟨u,rfl⟩ := listRep l
  induction u generalizing r with
  | nil =>
    have : r = 0 := a
    subst r
    rfl
  | cons p u ih =>
    rw [← consB,flatAdd,flatOne,addSupply] at a
    obtain ⟨i,j,b,c,rfl⟩ := a
    rw [← consB,addSupply]
    refine ⟨((i,0),single p),((j,0),ExactResources.bag u),?_,ih j c,
      Prod.ext (Prod.ext rfl (addZero _)) rfl⟩
    rw [oneSupply]
    exact makes (p := p) (i := ((i,0),0)) (j := (0,single p))
      ⟨⟨v _ _ b,rfl⟩,rfl⟩ rfl (Prod.ext (addZero _) (zeroAdd _))

theorem underDom (v : decor W H F D) (ξ) (ρ) :
    decor W H (ap W.tm (val W dom ξ ρ) F) (left W D) := by
  intro p r a
  rw [dom,ExactResources.lam,val,ask,unroll]
  let l := W.tm.arg p
  have k := many v l r a
  rw [val]
  unfold ExactResources.absV
  rw [val,val,val,val,val]
  refine ⟨l,((0,single p),0),((r,0),l),?_,k,?_⟩
  · rw [show W.tm.code l (W.tm.result p) = p from W.tm.eta p]
    exact ⟨rfl,rfl⟩
  exact Prod.ext (Prod.ext (zeroAdd _) (addZero _)) (zeroAdd _)

theorem underCod (v : decor W H F D) (ξ) (ρ) :
    decor W H (ap W.tm (val W cod ξ ρ) F) (right W D) := by
  intro p r a
  rw [cod,ExactResources.lam,val,ask,unroll,val]
  unfold ExactResources.absV
  rw [val,val,val,val,val]
  let l := W.tm.arg p
  refine makes (p := W.tm.result p) (i := ((r,0),0)) (j := ((0,single p),l))
    ⟨⟨v _ _ a,rfl⟩,rfl⟩ ?_ (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (zeroAdd _))
  refine ⟨l,((0,single p),0),(0,l),?_,(freshCost _ _).mpr rfl,Prod.ext (addZero _) (zeroAdd _)⟩
  rw [show W.tm.code l (W.tm.result p) = p from W.tm.eta p]
  exact ⟨rfl,rfl⟩

theorem underAll (v : decor W H F D) (ξ) (ρ) :
    decor W H (ap W.tm (val W all ξ ρ) F) (body W D) := by
  intro p r a
  rw [all,ExactResources.lam,val,ask,unroll,val]
  unfold ExactResources.absV
  rw [val,val,val,val]
  let l := W.ty.arg p
  refine makes (p := W.ty.result p) (i := ((r,0),0)) (j := ((0,single p),l))
    ⟨⟨v _ _ a,rfl⟩,rfl⟩ ?_ (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (zeroAdd _))
  refine ⟨l,((0,single p),0),(0,l),?_,(freshCost _ _).mpr rfl,Prod.ext (addZero _) (zeroAdd _)⟩
  rw [show W.ty.code l (W.ty.result p) = p from W.ty.eta p]
  exact ⟨rfl,rfl⟩

end Raw

end F17.FamilyTraces
