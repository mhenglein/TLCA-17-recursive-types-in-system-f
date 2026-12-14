import FrontierResearch.FamilyPrices.Action

/-! Each child is opened at the current result type and fold. Its address is substituted in the layer, and its requests are collected. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode endAt Jty Hom)
open FiniteSpecialisation.Relative (T)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
namespace Fold

def child (W : Web) (P : Pred W.D) : Event W :=
  fun a b k => a = endAt W k b ∧ P a

def pack (W : Web) (p z k) := endAt W (single (ask W z p) + k) p

def count (W : Web) (R : Type) [Cost R] : Hom (Bag W.D) (R × Bag W.D) where
  act l := (0,l)
  empty := rfl
  sum _ _ := Prod.ext (addZero _).symm rfl

theorem openChild (W : Web) (P : Pred W.D) (ξ : Env W.L R) (ρ : Env W.D R) :
    fires W (child W P) (count W R) (val W extract (shift W.D ξ) (push ρ)) := by
  rintro a b k ⟨rfl,h⟩
  clear h
  rw [extract,val,ask,unroll,val,val,val,val]
  let x := endAt W k b
  refine ⟨k,(0,single x),((0,k),0),?_,?_,Prod.ext
    (zeroAdd _) (addZero _)⟩
  · exact ⟨0,(0,single x),0,rfl,(zeroSupply _ _).mpr rfl,addZero _⟩
  change supply (liftV _ (fresh W.D R)) k _
  obtain ⟨l,rfl⟩ := listRep k
  clear x
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [← ExactResources.consB,addSupply]
    exact ⟨((0,single a),0),((0,ExactResources.bag l),0),
      (oneSupply _ _ _).mpr ⟨rfl,rfl⟩,ih,Prod.ext (Prod.ext (addZero _) rfl) (addZero _)⟩

theorem putAt {P : Pred W.D} {p z k} (h : H W (child W P) p z k) (out : W.D) :
    FamilyTraces.sends W enc p (pack W out z k) := by
  intro R _ ξ ρ
  rw [enc,val,ask,unroll,pack,endAt,val,unroll,val,unroll,val,val,val,val,val]
  let top := single (ask W z out)
  refine makes (p := z) (i := (0,top)) (j := (((0,single p),0),k)) rfl ?_
    (Prod.ext (zeroAdd _) rfl)
  refine makes (p := p) (i := (0,k)) (j := (((0,single p),0),0))
    ?_ ?_ (Prod.ext (zeroAdd _) (addZero _))
  · exact action _ _ _ _ (openChild W P _ _) _ _ _ h
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem put {P : Pred W.D} {p z k} (h : H W (child W P) p z k) :
    FamilyTraces.sends W enc p (pack W p z k) := putAt h p

end Fold

end F17.FamilyPrices
