import FrontierResearch.MarkerChanges.Controls

/-! An arbitrary split has to transmit the same marker
for the entire family of tests. -/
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

open TraceSubsets (thin Select monotone called)
variable {f : Node → Node}

open SuccessorStep (run fewer)
open MarkedObservations (fitsMembers member)
variable {L : SetL} {w : Bag Nat} {V : Test}

variable {b : Ty} {τ : Assign} {r : List Bool}

open ProperArguments (several AtArgument Single Rows)


def Requirement (t : Ty) (e d : Tm) :=
  (∃ f, Select e d f) ∧
  ∀ v, trace forest e d (dummy 1) v →
    ∃ u u' k b w z r, Station t e d v u u' k b w z r

theorem split (a : Embeds 0 (T t) t e d) : Requirement t e d := by
  obtain ⟨f,_,w⟩ := ExactResources.embedding forest a
  exact ⟨⟨f,fun u => (w u).1⟩,fun _ => station a⟩

theorem recursion (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    Requirement t e (CarrierAmplification.Full.decode t d) :=
  split (CarrierAmplification.Full.split o c h k)

end F17.MarkerChanges
