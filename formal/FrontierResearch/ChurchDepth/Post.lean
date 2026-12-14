import FrontierResearch.ChurchDepth.Direction

/-! Term application and type application have the same slot calculation for the converse direction. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

open FamilyPrices.Fold (up C B cod poly)

theorem after {A : Type} (J : Slot A W.D) {P : Event W} {u : Hom (Bag W.D) R}
    {G : Value W.D ((R × Bag W.D) × Bag A)} (m : upper W P (up A (up W.D u)) G)
    {q r} (h : ap W.tm G (ap J (liftV A (fresh W.D R)) (fresh A (R × Bag W.D)))
      (J.result (W.tm.result q)) ((r,W.tm.arg q),J.arg (W.tm.result q))) :
    ∃ a b k j, q = ask W (J.code j a) (J.code j b) ∧ r = u.act k ∧ P a b k := by
  obtain ⟨l,i,t,v,w,e⟩ := h
  obtain ⟨a,b,k,c,rfl,p⟩ := m _ _ v
  have z := congrArg W.tm.arg c
  have y := congrArg W.tm.result c
  simp only [ask,Slot.left,Slot.right] at z y
  subst l b
  rw [oneSupply] at w
  obtain ⟨j,x,f,o,g,rfl⟩ := w
  have d : x = ((0,single (J.code j a)),0) := Prod.ext o.1 o.2
  subst x
  rw [freshCost] at g
  subst f
  obtain ⟨t,s⟩ := Prod.mk.inj e
  obtain ⟨v,w⟩ := Prod.mk.inj t
  change u.act k + (0 + 0) = r at v
  change 0 + (single (J.code j a) + 0) = W.tm.arg q at w
  change 0 + (0 + j) = J.arg (W.tm.result q) at s
  simp only [zeroAdd,addZero] at v w s
  refine ⟨_,_,_,j,?_,v.symm,p⟩
  rw [ask,w,s,J.eta,W.tm.eta]

variable {P Q : Event W} {f : Nat → Tm}

theorem inspectC (h : bounds W P Q f) (s l) : bounds W P (C W Q) (cod s l f) := by
  intro R _ u ξ ρ i hi q r z
  have m := h _ (up W.D (up W.D u)) (shift W.D (shift W.D ξ)) (push (push ρ))
    (i+2) (higherUpper (higherUpper hi _) _)
  rw [cod,val,val,val,val,val,val] at z
  obtain ⟨a,b,k,j,x,y,v⟩ := after W.tm m (q := q) (r := r) z
  exact ⟨_,_,_,x,y,.move j v⟩

theorem inspectB (h : bounds W P Q f) (s) : bounds W P (B W Q) (poly s f) := by
  intro R _ u ξ ρ i hi q r z
  have m := h _ (up W.L (up W.D u)) (push (shift W.D ξ)) (shift W.L (push ρ))
    (i+1) (higherUpper (higherUpper hi _) _)
  rw [poly,val,val,val,val,val] at z
  obtain ⟨a,b,k,j,x,y,v⟩ := after W.ty m (q := q) (r := r) z
  exact ⟨_,_,_,x,y,.move j v⟩

theorem bounded (W : Web) (P : Event W) (s t) : bounds W P (event W P) (act s t) :=
  inspectB (inspectD (inspectC (inspectD
    (inspectB (inspectD (inspectB (inspectD (inspectC (upperVar W P) _ _) _ _) _) _ _) _)
      _ _) _ _) _ _) _

theorem actionUpper {P : Event W} (s t) (ξ : Env W.L R) (ρ : Env W.D R)
    {u : Hom (Bag W.D) R} {F} (v : upper W P u F) :
    upper W (event W P) u (ap W.tm (val W (liftD s t) ξ ρ) F) := by
  rw [liftD,ExactResources.lam]
  exact bounded W P s t R u ξ (front F ρ) 0 v

end F17.ChurchDepth
