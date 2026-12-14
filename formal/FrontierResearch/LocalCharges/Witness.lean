import FrontierResearch.LocalCharges.Source

/-! The hypotheses on the row hold on a line at every
closed carrier, independently of the policy. -/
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


structure Ready (t : Ty) (v : Node) : Prop where
  price : rigid forest t (copy t v)
  old : count 1 v = 0
  oldCopy : count 1 (copy t v) = 0
  new : count 3 v = 0
  newCopy : count 3 (copy t v) = 0

theorem existsReady (o : t.ok 0) : ∃ v, Ready t v := by
  let v := ChildChoices.line t 0 key
  have e : copy t v = v := ChildChoices.copyLine t 0 key
  refine ⟨v,?_⟩
  constructor
  · rw [e];exact ChargedTests.basic (ChildChoices.lineGuard _ _ _) o
  · exact MarkerChanges.plainCount _ (by decide)
  · rw [e];exact MarkerChanges.plainCount _ (by decide)
  · exact MarkerChanges.plainCount _ (by decide)
  rw [e];exact MarkerChanges.plainCount _ (by decide)

theorem absence (g : i ≠ j) (p : count i v = 0) (a : count i (copy t v) = 0) :
    count i (chosen t v j) = 0 := by
  have u : count i (tag v) = 0 := p
  unfold chosen input root gate tail point require ask skip answer
  rw [countGen,massZero,countApp,massOne,countGen,massOne,hit,if_neg g,
    countApp,massOne,countApp,pair,massSum,massOne,massOne,leafCount,u,a,
    countApp,massZero,countApp,massZero,leafCount]

theorem visible (v : Place b w z p t x y r) : Visible 1 3 p t x y := by
  induction v with
  | here => exact .here _ _ _
  | poly _ _ g => exact .poly _ g
  | right _ _ g => exact .right _ g
  | left _ _ _ g => exact .left _ _ g

theorem paired (o : t.ok 0) (g : Ready t v) :
    Input 1 3 (T t) (chosen t v 1) (chosen t v 3) ∧ count 3 (chosen t v 1) = 0 :=
  ⟨⟨by decide,absence (by decide) g.old g.oldCopy,visible (hereAt o v),
    rigidAt g.price _,rigidAt g.price _⟩,absence (by decide) g.new g.newCopy⟩

end F17.LocalCharges
