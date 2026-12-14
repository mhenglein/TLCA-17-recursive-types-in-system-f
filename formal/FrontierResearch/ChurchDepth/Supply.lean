import FrontierResearch.ChurchDepth.Action
import FrontierResearch.FamilyPrices.Mirror

/-! An argument bag in a domain action has exactly the requests of the component events. -/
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

open ExactResources (consB singleEq)

theorem mappedUpper {P : Event W} {u : Hom (Bag W.D) R}
    {G : Value W.D ((R × Bag W.D) × Bag W.D)}
    (m : ∀ q r, G q r → ∃ a b k, q = ask W a b ∧ r = ((u.act k,0),0) ∧ P a b k)
    {j c} (h : supply (ap W.tm G (fresh W.D (R × Bag W.D))) j c) :
    ∃ i k, Many W P i j k ∧ c = ((u.act k,0),i) := by
  obtain ⟨l,rfl⟩ := listRep j
  induction l generalizing c with
  | nil =>
    refine ⟨0,0,.nil,?_⟩
    rw [u.empty]
    exact h
  | cons b l ih =>
    rw [← consB,addSupply] at h
    obtain ⟨i,j,v,w,rfl⟩ := h
    obtain ⟨p,k,n,rfl⟩ := ih w
    rw [oneSupply] at v
    obtain ⟨d,x,y,r,s,rfl⟩ := v
    obtain ⟨a,z,f,e,rfl,t⟩ := m _ _ r
    have b' := congrArg W.tm.result e
    have d' := congrArg W.tm.arg e
    simp only [ask,Slot.left,Slot.right] at b' d'
    subst z d
    rw [freshCost] at s
    subst y
    refine ⟨single a + p,f + k,.cons t n,?_⟩
    rw [u.sum]
    exact Prod.ext (Prod.ext (by exact congrArg (· + u.act k) (addZero _))
      (by exact (congrArg (· + 0) (addZero _)).trans (addZero _)))
      (by exact congrArg (· + p) (zeroAdd _))

end F17.ChurchDepth
