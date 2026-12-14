import FrontierResearch.FamilyPrices.Mirror

/-! One typed pair works on the whole inductively generated class of finite H observations. Inputs to the carrier position must already be stored. -/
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

variable {P : Pred W.D} {p z : W.D} {k : Bag W.D}

theorem close (h : ∀ a, P a → ready W a) (v : H W (child W P) p z k) :
    ready W (pack W p z k) := by
  intro l x e
  have j := congrArg (fun a => W.tm.arg (W.ty.result a)) e
  have b := congrArg (fun a => W.tm.result (W.ty.result a)) e
  simp only [pack,endAt,Slot.right,Slot.left] at j b
  subst x l
  refine ⟨put v,?_⟩
  intro R _ ξ ρ
  obtain ⟨r,s⟩ := retH (returnsReady _ h ξ ρ) _ _ _ v
  have u := action (T Jty) Jty ξ ρ (readsReady _ h ξ ρ) _ _ _ r
  rw [addSupply]
  exact ⟨0,0,(oneSupply _ _ _).mpr u,s,addZero _⟩

theorem readBack {l} (h : ready W (endAt W l p)) :
    table W dec p (single (endAt W l p)) := by
  rw [table,raw,dec,val,unroll,val,val,val]
  exact ⟨l,(0,single (endAt W l p)),0,⟨0,_,0,rfl,rfl,addZero _⟩,
    (h l p rfl).2 _ _ _,addZero _⟩

theorem recorded (h : ∀ a, P a → ready W a) (v : H W (child W P) p z k) :
    trace W enc dec p (pack W p z k) := by
  refine ⟨put v _ _ _,0,?_,rfl⟩
  rw [addZero]
  exact readBack (close h v)

def step (W : Web) (P : Pred W.D) (q : W.D) :=
  ∃ p z k, H W (child W P) p z k ∧ q = pack W p z k

/-- Least set of stored observations closed under the H table. -/
def Tree (W : Web) (q : W.D) :=
  ∀ P : Pred W.D, (∀ a, step W P a → P a) → P q

theorem safe {q} (h : Tree W q) : ready W q := by
  apply h
  rintro _ ⟨_,_,_,v,rfl⟩
  exact close (fun _ => id) v

theorem allTrees (v : H W (child W (Tree W)) p z k) :
    trace W enc dec p (pack W p z k) :=
  recorded (fun _ => safe) v

theorem hasType :
    Has 0 [] enc (.arr (T Jty) Jty) ∧ Has 0 [] dec (.arr Jty (T Jty)) ∧
    ¬LeftInv dec enc :=
  ⟨typed.1,typed.2,fun h => ChoiceUnions.church _ _
    ⟨FiniteSpecialisation.Check.ok rfl,FiniteSpecialisation.Check.ok rfl,typed.1,typed.2,h⟩⟩

end Fold

end F17.FamilyPrices
