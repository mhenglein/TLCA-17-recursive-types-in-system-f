import FrontierResearch.ChurchDepth.Store
import FrontierResearch.ChurchDepth.Chain
import FrontierResearch.FamilyPrices.Collision

/-! A pair of labelled arms admits different child demands. The labels and the unaltered slots stay fixed. -/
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

open ChoiceUnions (need use d y input)
open FamilyPrices.Fold (B C H two)
open PackageDepth (arm fork spot)
open NestedChoices (sample)

theorem one {P : Event W} {x z j} (h : P x z j) :
    Many W P (single x) (single z) j := by
  simpa only [addZero] using Many.cons h Many.nil

variable {P : Event forest} {x z u v : Node} {j k : Bag Node}

theorem seed (P : Event forest) : event forest P sample sample 0 :=
  B.move (W := forest) (single 1) (FamilyPrices.Fold.D.move (W := forest) y
    (one (W := forest) (C.move (W := forest) (single input)
      (FamilyPrices.Fold.D.move (W := forest) (P := H forest P) y .nil))))

theorem wrap (h : H forest P x z j) :
    event forest P (EmptyPath.N x) (EmptyPath.N z) j :=
  B.move (W := forest) 0 (FamilyPrices.Fold.D.move (W := forest) y
    (one (W := forest) (C.move (W := forest) (single EmptyPath.support)
      (FamilyPrices.Fold.D.move (W := forest) y (one (W := forest) h)))))

noncomputable def pair (t : Nat) (x u : Node) := need (t+3)
  (forest.tm.code (single (arm t 0 x) + single (arm t 1 u)) y)

theorem armAt (t i : Nat) (h : P x z j) :
    B forest (FamilyPrices.Fold.D forest (C forest P)) (arm t i z) (arm t i x) j :=
  B.move (W := forest) (single (t+i)) (FamilyPrices.Fold.D.move (W := forest)
    (use (spot t) y) (one (W := forest) (C.move (W := forest) (single d) h)))

theorem forkAt (t : Nat) (h : P x z j) (g : P u v k) :
    H forest P (pair t x u) (pair t z v) (j+k) :=
  B.move (W := forest) (single (t+3)) (FamilyPrices.Fold.D.move (W := forest) y
    (two (W := forest) (armAt t 0 h) (armAt t 1 g)))

theorem stepAt (t : Nat) (h : P x z j) :
    event forest P (source t x) (source t z) (j+j) :=
  wrap (forkAt t h h)

end F17.ChurchDepth
