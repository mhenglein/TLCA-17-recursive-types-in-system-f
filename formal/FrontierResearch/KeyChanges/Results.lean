import FrontierResearch.KeyChanges.Agreement

/-! One charged address for every choice of selectors, policies
and stream, with both exact and separating tests. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open SuccessorStep (SetD SetL Test Assign Policy J base arr allT sub call atType needs interp)
open MarkerChanges (Diff plus contra result choiceAt)
variable {m : Policy} {U R : Test} {σ : Assign} {X Y : SetD}

open MarkerChanges (root answer dummy gate leafDistinct)
open FiniteSpecialisation.Relative (T)
open ChildChoices (copy up low plain plainLow typeCopy applyCopy pull point below)
open ProperArguments (room Rows several offers keyEq)
open TraceSubsets (Select thin)
variable {f : Node → Node} {i : Nat} {B : Rows}

open SuccessorStep (layerJ handler payload codeEq)
open ProperArguments (matrix)
open ChildChoices (first imageAt)
open ExactResources (nothing)


open LocalCharges (tag)
variable {P : SetD} {G : SetD → Prop}

variable {K : SetD}

open SuccessorStep (program)
open TraceSubsets (monotone called)
open MarkerChanges (consFits)
variable {u' v' z' : Node}

open ProperArguments (allBad minimal)
variable {g : Node → Node}

structure Match (t : Ty) (e d : Tm) (v q z z' : Node) (k : Bag Node) (w : Bag Nat)
    (r : List Bool) : Prop where
  start : trace forest e d (old t v) q
  delivery : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r
  marked : fits (fun n => n = 3) w
  agreement : ∀ g, Select e d g → ∀ m K R, treatsAlike R →
    let U := J (outer m R) t
    let b := sound (J m t) R v (key 1) K
    (U.holds (stage t e g v K z) ↔ b) ∧ (U.holds (stage t e g v K z') ↔ b)
  tests : ∀ g, Select e d g → ∀ f, Select e d f → ∀ m B,
    let U := J (outer (mid m) totalTest) t
    let K := thin e f (rows t B)
    let b := ∃ i, (J m t).holds (B i)
    (U.holds (stage t e g v K z) ↔ b) ∧ (U.holds (stage t e g v K z') ↔ b) ∧
    ∀ L, sub (plus K v) L →
      (allBad (J m t) B → Observed m t e g f v z z' w r B L
        (offer v (plus K v) _ (downPasses m t f))) ∧
      ((∀ i, minimal (J m t) (B i)) → Observed m t e g f v z z' w r B L
        (offer v (plus K v) _ (downMissing t f B)))

theorem atKey (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (i : trace forest e d (old t v) q) :
    ∃ z z' k w r, Match t e d v q z z' k w r := by
  obtain ⟨_,_,_,_,_,c⟩ := deliver a (challenge o p) i
  refine ⟨_,_,_,_,_,i,c,forced o a p c,fun _ g m K _ => readBack o a p c g m K,?_⟩
  intro g g₁ f s m B
  obtain ⟨l,h⟩ := readAll o a p c g₁ s m B
  exact ⟨l,h,fun _ u => ⟨fun b => allRows o a p c g₁ s b u,fun b => exactRows o a p c g₁ s b u⟩⟩

def Requirement (t : Ty) (e d : Tm) :=
  (∃ v, Pivot t e d v) ∧ (∃ f, Select e d f) ∧
  ∀ v, Pivot t e d v → ∀ q, trace forest e d (old t v) q →
    ∃ z z' k w r, Match t e d v q z z' k w r

theorem split (o : t.ok 0) (a : Embeds 0 (T t) t e d) : Requirement t e d := by
  obtain ⟨f,_,w⟩ := ExactResources.embedding forest a
  exact ⟨pivot a,⟨f,fun u => (w u).1⟩,fun _ g _ => atKey o a g⟩

open FiniteSpecialisation.Relative (a) in
theorem recursion (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T FiniteSpecialisation.Relative.a))) (k : Algebra.Law t e d) :
    Requirement t e (CarrierAmplification.Full.decode t d) :=
  split o (CarrierAmplification.Full.split o c h k)

end F17.KeyChanges
