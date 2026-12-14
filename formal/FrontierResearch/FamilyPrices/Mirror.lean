import FrontierResearch.FamilyPrices.Put

/-! The same alignment can be read in reverse, paying the inherited demands separately at zero. -/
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

def returns (W : Web) (P Q : Event W) (F : Value W.D R) :=
  ∀ a b l, P a b l → Q b a l ∧ supply F l 0

variable {P Q : Event W} {F : Value W.D R}

theorem backwards (v : returns W P Q F) {i j k} (h : Many W P i j k) :
    Many W Q j i k ∧ supply F k 0 := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | cons p _ h =>
    obtain ⟨x,y⟩ := v _ _ _ p
    exact ⟨.cons x h.1,(addSupply _ _ _ _).mpr ⟨0,0,y,h.2,addZero _⟩⟩

theorem retD (v : returns W P Q F) : returns W (D W P) (D W Q) F := by
  intro a b k h
  cases h with
  | move z g =>
    have u := backwards v g
    exact ⟨.move z u.1,u.2⟩

theorem retC (v : returns W P Q F) : returns W (C W P) (C W Q) F := by
  intro a b k h
  cases h with
  | move z g =>
    have u := v _ _ _ g
    exact ⟨.move z u.1,u.2⟩

theorem retB (v : returns W P Q F) : returns W (B W P) (B W Q) F := by
  intro a b k h
  cases h with
  | move z g =>
    have u := v _ _ _ g
    exact ⟨.move z u.1,u.2⟩

theorem retH (v : returns W P Q F) : returns W (H W P) (H W Q) F :=
  retB (retD (retB (retD (retC v))))

def ready (W : Web) (q : W.D) :=
  ∀ l p, q = endAt W l p →
    FamilyTraces.sends W enc p q ∧
    ∀ (R : Type) [Cost R] (ξ : Env W.L R) (ρ : Env W.D R), supply (val W builder ξ ρ) l 0

def inverse (W : Web) (P : Event W) : Event W := fun b a k => P a b k

def free (W : Web) (R : Type) [Cost R] : Hom (Bag W.D) R where
  act _ := 0
  empty := rfl
  sum _ _ := (addZero _).symm

theorem returnsReady (W : Web) {P : Pred W.D} (h : ∀ a, P a → ready W a)
    (ξ : Env W.L R) (ρ : Env W.D R) :
    returns W (child W P) (inverse W (child W P)) (val W builder ξ ρ) :=
  fun a b k v => ⟨v,(h a v.2 k b v.1).2 R ξ ρ⟩

theorem readsReady (W : Web) {P : Pred W.D} (h : ∀ a, P a → ready W a)
    (ξ : Env W.L R) (ρ : Env W.D R) :
    fires W (inverse W (child W P)) (free W R) (val W enc ξ ρ) :=
  fun a b k v => (h b v.2 k a v.1).1 R ξ ρ

end Fold

end F17.FamilyPrices
