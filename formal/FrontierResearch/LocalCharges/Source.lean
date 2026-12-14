import FrontierResearch.LocalCharges.Diagonal

/-! The actual first-map request is rigid at the free tariff
and has nonzero charge at both keys. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}

variable {a : Ty} {u' v' q : Node} {l : List Bool}
open FiniteSpecialisation.Relative (T)
open MarkerChanges (dummy Station)

open SuccessorStep (Policy SetD SetL Test Assign base J arr call atType layerJ handler payload sub codeEq)
open MarkerChanges (env plus root answer leafDistinct miss)
open ChildChoices (copy low up outside)
variable {m : Policy} {U : Test} {i j : Nat} {X Y : SetD} {f : Node → Node}

open MarkerChanges (countGen countApp leafCount massOne massZero massSum hit)
open ExactResources.Cost (addZero)
open TraceRelabeling (priceAt priceAsk priceSkip choice imp)


theorem pricePoint (P X : Value Node Int) (t v) :
    interp (market (freeRates forest)) (.arr (.var 0) ((t.liftAt 0).liftAt 0))
      (front X (front P (empty _ _))) (point t v) =
      imp (supply X (pair v)) (test free t (copy t v)) := by
  have w : interp free ((t.liftAt 0).liftAt 0) (front X (front P (empty _ _))) = test free t :=
    (ChargedTests.weak _ _ _ _ _).trans (ChargedTests.weak _ _ _ _ _)
  unfold point
  unfold free at w
  rw [interp,w]
  change (fun r => ∀ i, supply X (forest.tm.arg (forest.tm.code (pair v) (copy t v))) i →
    test free t (forest.tm.result (forest.tm.code (pair v) (copy t v))) (r+i)) = _
  rw [forest.tm.left,forest.tm.right];rfl

theorem rigidAt (g : rigid forest t (copy t v)) (i) : rigid forest (T t) (chosen t v i) := by
  let m := market (freeRates forest)
  intro r
  unfold chosen input root gate tail test T RAlg
  simp only [priceAt,priceAsk,priceSkip]
  rw [EmptyPath.emptyChoice]
  have ep (P : Value Node Int) : (fun X => imp
      (interp (market (freeRates forest)) (.arr (.var 0) ((t.liftAt 0).liftAt 0))
        (front X (front P (empty _ _))) (point t v)) (P (answer v))) =
      (fun X => imp (imp (supply X (pair v)) (test m t (copy t v))) (P (answer v))) :=
    funext fun X => congrArg (fun q => imp q (P (answer v))) (pricePoint P X t v)
  change (∀ P : Value Node Int, ∀ j, choice m (single i)
    (fun X => imp (interp (market (freeRates forest)) (.arr (.var 0) ((t.liftAt 0).liftAt 0))
      (front X (front P (empty _ _))) (point t v)) (P (answer v))) j →
    P (answer v) (r+j)) ↔ _
  simp only [ep]
  change (∀ P : Value Node Int, ∀ j, choice m (single i)
    (fun X => imp (imp (supply X (pair v)) (test m t (copy t v))) (P (answer v))) j →
    P (answer v) (r+j)) ↔ _
  have u (k) : supply zero (pair v) k ↔ k = 0 := by
    rw [zero,ChargedTests.exactly,ChargedTests.labelZero]
  have fixedAt (P : Value Node Int) (j) :
      choice m (single i)
        (fun X => imp (imp (supply X (pair v)) (test m t (copy t v))) (P (answer v))) j ↔
        P (answer v) j := by
    have cost : ∀ k, test m t (copy t v) k ↔ k = 0 := g
    constructor
    · intro a
      have f := a _ _ (.inr ⟨rfl,rfl⟩) 0 ((oneSupply _ _ _).mpr rfl)
      simp only [Int.add_zero] at f
      simpa using f 0 (fun i e => (cost _).mpr (by rw [(u _).mp e];rfl))
    rintro a L X (rfl|⟨rfl,rfl⟩) k p
    · exact False.elim ((oneSupply _ _ _).mp p)
    rw [oneSupply] at p
    have r : k = 0 := p
    intro l e
    have d := (cost _).mp (e 0 ((u _).mpr rfl))
    rwa [r,show l = 0 by omega,Int.add_zero,Int.add_zero]
  simp only [fixedAt]
  constructor
  · intro a;simpa using a (fun _ i => i = 0) 0 rfl
  rintro rfl P j p;simpa

theorem hereAt (o : t.ok 0) (v) :
    Place (BinderPrices.inner t) 0 (tail t v) true (T t)
      (chosen t v 1) (chosen t v 3) [true,false] := by
  rw [(BinderPrices.reset o).1,BinderPrices.body,(BinderPrices.reset o).2]
  unfold chosen input root gate ask require
  rw [← addZero (single _),← addZero (single (forest.ty.code (single 3) _))]
  apply Place.poly
  apply Place.left
  rw [← addZero (single 1),← addZero (single 3)]
  exact .here

theorem billAt (o : t.ok 0) (v h) :
    localBill (BinderPrices.inner t) (tail t v) h = h key + h (tag v) := by
  unfold localBill BinderPrices.inner tail point ask skip
  rw [BinderPrices.occurrences,forest.tm.left,forest.tm.right,weightOne,
    BinderPrices.occurrences,forest.tm.left,forest.tm.right,weightZero,
    BinderPrices.occurrences,forest.tm.left,forest.tm.right,weightZero,
    BinderPrices.occurrences, BinderPrices.occurrences,forest.tm.left,forest.tm.right,
    BinderPrices.independent forest o,pair,weightSum,weightOne,weightOne]
  change (0 : Int) - 0 - 0 - (0 - (h key + h (tag v))) = _
  omega

end F17.LocalCharges
