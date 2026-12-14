import FrontierResearch.ChurchDepth.Transfer

/-! Any closed decoder needs one output separating an input from all others, even before typing. -/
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

open ExactResources (step coin query independent distinguish zeroCost sound)

def loses (W : Web) (e : Tm) :=
  ∃ p v, p ≠ v ∧ ∀ q, table W e q (single p) → table W e q (single v)

theorem noRead {e : Tm} (u : loses W e) (f : Value W.D (Bag W.D))
    (free : ∀ a i, f a i → i = 0) :
    ap W.tm f (table W e) ≠ coin W.D := by
  rintro h
  obtain ⟨p,v,n,b⟩ := u
  have k : ap W.tm f (table W e) p (single p) := by rw [h]; rfl
  obtain ⟨l,i,j,a,g,z⟩ := k
  have y := free _ _ a
  subst i
  rw [zeroAdd] at z
  subst j
  obtain ⟨q,s,rfl,t,y⟩ := distinguish g
  have m : ap W.tm f (table W e) p (single v) := by
    exact ⟨_,0,_,a,(addSupply _ _ _ _).mpr
      ⟨_,_,(oneSupply _ _ _).mpr (b q t),y,addZero _⟩,zeroAdd _⟩
  rw [h] at m
  exact n (ExactResources.singleEq m).symm

theorem noRaw {e d : Tm} (u : loses W e) (he : e.bound 0) (hd : d.bound 0) :
    ¬ LeftInv d e := by
  intro inv
  let x := coin W.D
  let ξ := empty W.L (Bag W.D)
  let ρ := empty W.D (Bag W.D)
  have m (b : Tm) (a : b.bound 0) : val W b ξ (front x ρ) = raw W b :=
    independent W a (by simp)
  have v := sound W ξ (front x ρ) inv
  rw [val,val,val,m d hd,m e he] at v
  apply noRead u (raw W d) (fun _ _ a => zeroCost W a)
  rw [← query]
  exact v

end F17.ChurchDepth
