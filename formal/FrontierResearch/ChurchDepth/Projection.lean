import FrontierResearch.ChurchDepth.Fixed
import FrontierResearch.ChildRequests.Store

/-! Reading a child incurs exactly its two bags. A single input request selects one argument. -/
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

open TraceRelabeling (flat flatAdd flatOne)
open ChildRequests.Pack (lifting)

def labels (W : Web) := flat W.ty.arg
def demands (W : Web) := flat (fun a => W.tm.arg (W.ty.result a))

def bill (W : Web) (R : Type) [Cost R] :
    Hom (Bag W.D) ((R × Bag W.L) × Bag W.D) where
  act k := ((0,labels W k),demands W k)
  empty := rfl
  sum _ _ := Prod.ext (Prod.ext (addZero _).symm (flatAdd _ _ _)) (flatAdd _ _ _)

theorem extraction (W : Web) (ξ : Env W.L R) (ρ : Env W.D (R × Bag W.L)) :
    ∀ q r, val W extract (shift W.D (push ξ)) (push ρ) q r →
    ∃ a b k, q = ask W a b ∧ r = (bill W R).act k ∧ project W a b k := by
  intro q r
  rw [extract,val,val,val,val,val]
  change ap W.tm (ap W.ty (fresh _ _) (liftV W.D (liftV W.D (fresh W.L R))))
    (liftV W.D (fresh W.D (R × Bag W.L))) (W.tm.result q) (r,W.tm.arg q) → _
  rintro ⟨l,_,j,⟨u,x,b,h,c,rfl⟩,a,e⟩
  have eb : b = (((0,u),0),0) := by
    rw [lifting,lifting,freshCost] at c
    exact Prod.ext (Prod.ext c.1.1 c.1.2) c.2
  have ej : j = ((0,l),0) := by
    rw [lifting,freshCost] at a
    exact Prod.ext a.1 a.2
  let z := W.tm.result q
  let p := W.ty.code u (W.tm.code l z)
  change x = (0,single p) at h
  subst x b j
  obtain ⟨er,eq⟩ := Prod.mk.inj e
  change (0 : (R × Bag W.L) × Bag W.D) + ((0,u),0) + (0,l) = r at er
  change single p + 0 + 0 = W.tm.arg q at eq
  rw [zeroAdd] at er
  rw [addZero,addZero] at eq
  refine ⟨p,z,single p,?_,?_,?_,rfl⟩
  · rw [ask,eq]
    exact (W.tm.eta q).symm
  · rw [← er]
    simp only [bill,labels,demands,flatOne,p,Slot.left,Slot.right]
    exact Prod.ext (addZero _) (zeroAdd _)
  simp only [p,Slot.right]

theorem oneUse {S : Type} [Cost S] {V : Value W.D S} {g : S → Bag W.D}
    (o : g 0 = 0) (plus : ∀ i j, g (i+j) = g i + g j)
    (s : ∀ a r, V a r → ∃ p, g r = single p)
    {l r} (h : supply V l r) : (g r = 0 → l = 0) ∧
    ∀ p, g r = single p → ∃ b, l = single b ∧ V b r := by
  obtain ⟨m,rfl⟩ := listRep l
  induction m generalizing r with
  | nil =>
    rw [show r = 0 from h,o]
    exact ⟨fun _ => rfl,fun p e => (ExactResources.singleNe p e.symm).elim⟩
  | cons b m ih =>
    rw [← ExactResources.consB,addSupply] at h
    obtain ⟨i,j,a,v,rfl⟩ := h
    obtain ⟨p,w⟩ := s b i ((oneSupply _ _ _).mp a)
    constructor
    · intro e
      rw [plus,w] at e
      exact (ExactResources.singleNe p (ExactResources.sumZero e).1).elim
    intro x e
    rw [plus,w] at e
    rcases ExactResources.sumOne e with ⟨_,u⟩|⟨u,_⟩
    · have y := (ih v).1 u
      rw [← ExactResources.consB,y,addZero]
      rw [y,zeroSupply] at v
      rw [v,addZero]
      exact ⟨b,rfl,(oneSupply _ _ _).mp a⟩
    exact (ExactResources.singleNe p u).elim

end F17.ChurchDepth
