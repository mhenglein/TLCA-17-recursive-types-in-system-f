import FrontierResearch.ChildRequests.Recovery

/-! An outer request i, followed by an inner request j for a result of the step map. No single permitted label set can meet both requests. -/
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

open ExactResources (Policy init interp Assignment fits fitsOne fitsEmpty offer provided
  provides supports suppliesZero step)
variable {i j : W.L} {z : W.D} {L : Pred W.L} {G : Pred W.D}

def inner (W : Web) (j : W.L) (z : W.D) := require W (single j) (skip W z)
def request (W : Web) (j z) := require W 0 (ask W (skip W (inner W j z)) (skip W z))
def outer (W : Web) (i j z) := require W (single i) (ask W (request W j z) z)
def test (W : Web) (i j z) := input W z (single (skip W (outer W i j z)))

def free (x : Value A R) := ∀ p r, x p r → r = 0

theorem supplyFree {x : Value A R} (u : free x) {l r} (h : supply x l r) : r = 0 := by
  obtain ⟨t,rfl⟩ := listRep l
  induction t generalizing r with
  | nil => exact h
  | cons a t ih =>
    rw [← ExactResources.consB,addSupply] at h
    obtain ⟨i,k,v,w,rfl⟩ := h
    rw [u _ _ ((oneSupply _ _ _).mp v),ih w,addZero]

theorem apFree (J : Slot A B) {x : Value A R} {f : Value B R}
    (v : free f) (h : free x) : free (ap J f x) := by
  rintro p _ ⟨_,_,_,u,w,rfl⟩
  rw [v _ _ u,supplyFree h w,addZero]

theorem missing (e : ¬L j) (z : W.D) (c : R) (g : Value W.D R) :
    free (absV W.tm (ap W.tm
      (ap W.ty (ap W.tm (liftV W.D (tagAt (skip W (inner W j z)) c)) (fresh W.D R))
        (liftV W.D (offer R L))) (liftV W.D g))) := by
  rw [raised,skip,top]
  rintro p r ⟨_,_,_,⟨l,_,_,⟨u,_⟩,v,_⟩,_,_⟩
  have h := congrArg W.ty.arg u
  simp only [inner,require,Slot.left] at h
  rw [h,lifting,oneSupply] at v
  exact False.elim (e v.1.1)

theorem avoids (e : ¬L j) (z : W.D) (G : Pred W.D) (ξ : Env W.L (Bag W.D)) (ρ)
    (r : Bag W.D) :
    ¬val W projectStep (front (offer _ L) ξ) (front (offer _ G) ρ) (request W j z) r := by
  intro h
  let x := skip W (inner W j z)
  let c := single z
  have v : ap W.tm (ap W.tm
      (ap W.ty (val W projectStep (front (offer _ L) ξ) (front (offer _ G) ρ)) (noneV _ _))
        (tagAt x c)) (noneV _ _) z (r+c) :=
    ⟨0,r+c,0,⟨single x,r,c,⟨0,r,0,h,rfl,addZero _⟩,
      (oneSupply _ _ _).mpr ⟨rfl,rfl⟩,rfl⟩,rfl,addZero _⟩
  rw [projectStep,ExactResources.gen,ExactResources.lam,ExactResources.lam] at v
  simp only [val] at v
  have a := apFree W.ty (x := noneV W.L (Bag W.D)) (f := offer _ G)
    (fun _ _ u => u.2) (fun _ _ u => False.elim u)
  have b := apFree W.tm a (missing e z c (offer _ G))
  have d := apFree W.tm b (x := noneV W.D _) (fun _ _ u => False.elim u) z (r+c) v
  exact ExactResources.singleNe _ (ExactResources.sumZero d).2

end Pack

end F17.ChildRequests
