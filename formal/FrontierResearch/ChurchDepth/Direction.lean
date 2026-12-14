import FrontierResearch.ChurchDepth.Supply

/-! The converse direction for the action. A domain has one head request and all subordinate requests. -/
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

def upper (W : Web) (P : Event W) (u : Hom (Bag W.D) R) (F : Value W.D R) :=
  ∀ q r, F q r → ∃ a b k, q = ask W a b ∧ r = u.act k ∧ P a b k

variable {P Q : Event W} {f : Nat → Tm}

def bounds (W : Web) (P Q : Event W) (f : Nat → Tm) :=
  ∀ (R : Type) [Cost R] (u : Hom (Bag W.D) R) (ξ : Env W.L R)
    (ρ : Env W.D R) i, upper W P u (ρ i) →
      upper W Q u (val W (f i) ξ ρ)

open FamilyPrices.Fold (up dom)

theorem higherUpper {u : Hom (Bag W.D) R} {F} (v : upper W P u F) (Y : Type) :
    upper W P (up Y u) (liftV Y F) := by
  rintro q ⟨r,l⟩ ⟨a,e⟩
  obtain ⟨x,y,k,b,c,d⟩ := v _ _ a
  exact ⟨x,y,k,b,Prod.ext c e,d⟩

theorem inspectD (h : bounds W P Q f) (s l) :
    bounds W P (FamilyPrices.Fold.D W Q) (dom s l f) := by
  intro R _ u ξ ρ i hi q r z
  have m := h _ (up W.D (up W.D u)) (shift W.D (shift W.D ξ)) (push (push ρ))
    (i+2) (higherUpper (higherUpper hi _) _)
  rw [dom,val,val,val,val,val,val] at z
  let x := W.tm.result (W.tm.result q)
  obtain ⟨j,a,b,v,w,e⟩ := z
  change a.1 = (0,single (W.tm.code j x)) ∧ a.2 = 0 at v
  obtain ⟨k,t,g,rfl⟩ := mappedUpper (W := W) (P := Q) (u := u) m w
  have c : a = ((0,single (W.tm.code j x)),0) := Prod.ext v.1 v.2
  subst a
  obtain ⟨d,y⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := Prod.mk.inj d
  change 0 + u.act t = r at a
  change single (W.tm.code j x) + 0 = W.tm.arg q at b
  change 0 + k = W.tm.arg (W.tm.result q) at y
  rw [zeroAdd] at a y
  rw [addZero] at b
  refine ⟨_,_,t,?_,a.symm,FamilyPrices.Fold.D.move (W := W) x g⟩
  rw [ask,b,y]
  unfold x
  rw [W.tm.eta,W.tm.eta]

theorem upperVar (W : Web) (P : Event W) : bounds W P P var :=
  fun _ _ _ _ _ _ v => v

end F17.ChurchDepth
