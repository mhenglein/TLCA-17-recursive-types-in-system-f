import FrontierResearch.ChildRequests.Two

/-! Separate labels into two tests. Projecting the marked child through the iterator forces the same answer binder at both levels. -/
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

def menu (W : Web) (i j : W.L) : Policy W where
  permits L _ := L i → ¬L j
  all _ h := False.elim h

def select (W : Web) (i j : W.L) (z : W.D) : Pred W.D := fun t => outer W i j z = t

theorem absent (v : (menu W i j).permits L G) (A : Pred W.D) (y : W.D) (r) :
    ¬ap W.tm (ap W.ty (step W project (offer _ (select W i j z))) (offer _ L))
      (offer _ A) y r := by
  rw [step,raw,project,ExactResources.lam,ExactResources.gen,ExactResources.lam,val,val,val]
  change ¬ap W.tm (ap W.ty (point _ (outer W i j z)) (offer _ L))
    (val W projectStep (front (offer _ L) (empty _ _))
      (front (offer _ A) (front (offer _ (select W i j z)) (empty _ _)))) y r
  rintro ⟨k,u,s,h,w,_⟩
  rw [outer,require,ChildRequests.project,oneSupply] at h
  have d := congrArg W.tm.arg h.1
  simp only [ask,Slot.left] at d
  rw [← d,oneSupply] at w
  exact avoids (v h.2.1) z A _ _ s w

theorem hidden (i j : W.L) (z) (σ : Assignment W) :
    supports (raw W project) (fun q => fits (select W i j z) (W.tm.arg q) →
      interp (menu W i j) M σ (W.tm.result q)) := by
  intro q r v t
  rw [ExactResources.zeroCost W v] at v
  let x := W.tm.result q
  have e : step W project (offer _ (select W i j z)) x 0 :=
    ⟨W.tm.arg q,0,0,by rw [show x = W.tm.result q from rfl,W.tm.eta]; exact v,
      provided t _,addZero _⟩
  change interp (menu W i j) M σ x
  rw [M,interp]
  intro L P l g
  rw [interp]
  intro h
  let a := W.ty.result x
  let A := interp (menu W i j) alg (front P σ)
  have m : ap W.ty (step W project (offer _ (select W i j z))) (offer _ L) a 0 :=
    ⟨W.ty.arg x,0,0,by rw [show a = W.ty.result x from rfl,W.ty.eta]; exact e,
      provided g _,addZero _⟩
  exact False.elim (absent (z := z) l A (W.tm.result a) 0
    ⟨W.tm.arg a,0,0,by rw [W.tm.eta]; exact m,provided h _,addZero _⟩)

end Pack

end F17.ChildRequests
