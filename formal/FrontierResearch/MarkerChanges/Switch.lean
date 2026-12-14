import FrontierResearch.MarkerChanges.Single

/-! One marker changes. Both endpoint prices are rigid,
even when the carrier has no closed inhabitant. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

open ExactResources (weight weightOne weightZero weightSum)
open scoped ChargedTests
open ChargedTests (rigid price Rates Plan standard amount bill freeRates market test)
variable {s t : Ty} {e d : Tm} {u' v' : Node} {k l : Bag Node}

variable {start : Bag Node}

open ExactResources (fits fitsOne fitsEmpty fitsAt sumZero sumOne)
open ChargedTests (transfers other equalBill)
open ChildChoices (sumFits)

open SuccessorStep (Policy Test SetD SetL Assign sub J call atType base codeEq trial
  allT arr layer layerJ handler payload needs trim trimmed)
open FiniteSpecialisation.Relative (T a)
open ChildChoices (copy up low plain plainLow noMark typeCopy applyCopy pull outside
  stamp point pushSet rename)
variable {m : Policy} {U X : Test} {σ : Assign} {x y : SetD}

open TraceRelabeling (priceAt priceAsk priceSkip imp choice)
open EmptyPath (emptyChoice)
open SuccessorStep (interp closed program)

noncomputable def gate (i : Nat) :=
  require forest (single i) (skip forest (skip forest (skip forest (leaf 0))))
noncomputable def root (q z : Node) := require forest 0 (ask forest q z)
noncomputable def dummy (i : Nat) := root (gate i) (leaf 0)

theorem dummyPrice (t i) : rigid forest (T t) (dummy i) := by
  let m := market (freeRates forest)
  intro r
  unfold dummy root gate ChargedTests.test T RAlg
  simp only [priceAt,priceAsk,priceSkip]
  rw [emptyChoice]
  have fixedAt (P : Value Node Int) (j) :
      choice m (single i) (fun _ => P (leaf 0)) j ↔ P (leaf 0) j := by
    constructor
    · intro v
      simpa using v _ _ (.inr ⟨rfl,rfl⟩) 0 ((oneSupply _ _ _).mpr rfl)
    rintro a L X (rfl|⟨rfl,rfl⟩) k u
    · exact False.elim ((oneSupply _ _ _).mp u)
    rw [oneSupply] at u
    have r : k = 0 := u
    rwa [r,Int.add_zero]
  change (∀ P : Value Node Int, ∀ j, choice m (single i) (fun _ => P (leaf 0)) j →
    P (leaf 0) (r+j)) ↔ _
  simp only [fixedAt]
  constructor
  · intro v;simpa using v (fun _ i => i = 0) 0 rfl
  rintro rfl P j p;simpa

theorem dummyCount (a : i ≠ j) : count i (dummy j) = 0 := by
  unfold dummy root gate ask skip require
  rw [countGen,massZero,countApp,massOne,leafCount,countGen,massOne,countApp,massZero,
    countApp,massZero,countApp,massZero,leafCount,hit,if_neg a]

theorem dummyInput (t) : Input 1 3 (T t) (dummy 1) (dummy 3) := by
  refine ⟨by decide,dummyCount (by decide),?_,dummyPrice _ _,dummyPrice _ _⟩
  unfold dummy root gate ask skip require
  apply Visible.poly
  rw [← addZero (single _),← addZero (single (forest.ty.code (single 3) _))]
  apply Visible.left
  rw [← addZero (single 1),← addZero (single 3)]
  exact Visible.here _ _ _

end F17.MarkerChanges
