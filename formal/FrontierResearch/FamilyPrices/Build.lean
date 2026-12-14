import FrontierResearch.FamilyPrices.Tree

/-! No arity restriction. Every input to the first map may have an independent previously stored child. -/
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

variable {P Q : Event W}

theorem manyMono (h : ∀ a b l, P a b l → Q a b l) {i j k}
    (u : Many W P i j k) : Many W Q i j k := by
  induction u with
  | nil => exact .nil
  | cons x _ y => exact .cons (h _ _ _ x) y

theorem monoD (h : ∀ a b l, P a b l → Q a b l) : ∀ a b l, D W P a b l → D W Q a b l := by
  intro _ _ _ u
  cases u with
  | move x j => exact .move x (manyMono h j)

theorem monoC (h : ∀ a b l, P a b l → Q a b l) : ∀ a b l, C W P a b l → C W Q a b l := by
  intro _ _ _ u
  cases u with
  | move x j => exact .move x (h _ _ _ j)

theorem monoB (h : ∀ a b l, P a b l → Q a b l) : ∀ a b l, B W P a b l → B W Q a b l := by
  intro _ _ _ u
  cases u with
  | move x j => exact .move x (h _ _ _ j)

theorem builds {p z k} (v : H W (child W (Tree W)) p z k) :
    Tree W (pack W p z k) := by
  intro P a
  have h : ∀ u b l, child W (Tree W) u b l → child W P u b l :=
    fun _ _ _ e => ⟨e.1,e.2 P a⟩
  exact a _ ⟨_,_,_,monoB (monoD (monoB (monoD (monoC h)))) _ _ _ v,rfl⟩

def allAt (W : Web) (P : Pred W.D) (p : W.D) :=
  ∀ h, member h (W.tm.arg (W.ty.result p)) →
  ∀ j, member j (W.tm.arg (W.ty.result h)) → P (W.tm.result j)

theorem expose {q} (a : Tree W q) : ∃ l p, q = endAt W l p := by
  apply a
  rintro _ ⟨_,_,_,_,rfl⟩
  exact ⟨_,_,rfl⟩

theorem manyFrom (P : Pred W.D)
    (h : ∀ z, P z → ∃ b k, Q z b k) (l) (u : ∀ z, member z l → P z) :
    ∃ j k, Many W Q l j k := by
  obtain ⟨t,rfl⟩ := listRep l
  induction t with
  | nil => exact ⟨_,_,.nil⟩
  | cons x t ih =>
    obtain ⟨b,k,v⟩ := h x (u x ⟨_,rfl,List.mem_cons_self⟩)
    obtain ⟨_,_,j⟩ := ih fun y e => u y (by
      obtain ⟨r,o,z⟩ := e
      exact ⟨x::r,by rw [← ExactResources.consB,o,ExactResources.consB], List.mem_cons_of_mem _ z⟩)
    exact ⟨_,_,.cons v j⟩

theorem over {p : W.D} (v : allAt W (Tree W) p) :
    ∃ z k, H W (child W (Tree W)) p z k := by
  let M := C W (child W (Tree W))
  have each (j) (h : Tree W (W.tm.result j)) : ∃ b k, M j b k := by
    obtain ⟨l,x,o⟩ := expose h
    have u : child W (Tree W) (W.tm.result j) x l := ⟨o,h⟩
    exact ⟨_,_,by simpa only [Slot.eta] using C.move (W.tm.arg j) u⟩
  have next (a : W.D) (h : ∀ j, member j (W.tm.arg (W.ty.result a)) → Tree W (W.tm.result j)) :
      ∃ b k, B W (D W M) b a k := by
    obtain ⟨_,_,u⟩ := manyFrom (W := W) _ each _ h
    have r := B.move (W.ty.arg a) (D.move (W.tm.result (W.ty.result a)) u)
    rw [W.tm.eta,W.ty.eta] at r
    exact ⟨_,_,r⟩
  obtain ⟨_,_,u⟩ := manyFrom (W := W) (Q := inverse W (B W (D W M))) _ next _ v
  have flip {i j k} (z : Many W (inverse W (B W (D W M))) i j k) :
      Many W (B W (D W M)) j i k := by
    induction z with
    | nil => exact .nil
    | cons x _ o => exact .cons x o
  have r := B.move (W.ty.arg p) (D.move (W.tm.result (W.ty.result p)) (flip u))
  rw [W.tm.eta,W.ty.eta] at r
  exact ⟨_,_,r⟩

end Fold

end F17.FamilyPrices
