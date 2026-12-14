import FrontierResearch.MarkerChanges.Target

/-! The visible edit fixes the entire path through the
carrier. A fresh use of the path may choose new assignments. -/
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


inductive Place (b : Ty) (w : Bag Nat) (z : Node) :
    Bool → Ty → Node → Node → List Bool → Prop where
  | here : Place b w z false (.all b)
      (forest.ty.code (single 1+w) z) (forest.ty.code (single 3+w) z) []
  | poly {p u v a r : _} (l) : Place b w z p a u v r →
      Place b w z p (.all a) (forest.ty.code l u) (forest.ty.code l v) (true::r)
  | left {p u v a c r : _} (k q) : Place b w z (!p) a u v r →
      Place b w z p (.arr a c) (forest.tm.code (single u+k) q)
        (forest.tm.code (single v+k) q) (false::r)
  | right {p u v a c r : _} (k) : Place b w z p c u v r →
      Place b w z p (.arr a c) (forest.tm.code k u) (forest.tm.code k v) (true::r)

theorem choose (a : Visible 1 3 p t u v) : ∃ b w z r, Place b w z p t u v r := by
  induction a with
  | here => exact ⟨_,_,_,_,.here⟩
  | poly _ _ ih =>
    obtain ⟨_,_,_,_,g⟩ := ih
    exact ⟨_,_,_,_,.poly _ g⟩
  | left _ _ _ ih =>
    obtain ⟨_,_,_,_,g⟩ := ih
    exact ⟨_,_,_,_,.left _ _ g⟩
  | right _ _ ih =>
    obtain ⟨_,_,_,_,g⟩ := ih
    exact ⟨_,_,_,_,.right _ g⟩

inductive Use (M : Policy) (b : Ty) (w : Bag Nat) (z : Node) (y : SetD) (τ : Assign) :
    Bool → Ty → Node → Node → List Bool → SetD → Assign → Prop where
  | here : Use M b w z y τ false (.all b)
      (forest.ty.code (single 1+w) z) (forest.ty.code (single 3+w) z) [] y τ
  | poly {p u v a r l x σ L X : _} :
      Diff p (interp M (.all a) σ) x (forest.ty.code l u) (forest.ty.code l v) →
      M.permits L X → fits L l →
      Use M b w z y τ p a u v r (atType x L) (front X σ) →
      Use M b w z y τ p (.all a) (forest.ty.code l u) (forest.ty.code l v) (true::r) x σ
  | left {p u v a c r k q x σ o : _} :
      Diff p (interp M (.arr a c) σ) x (forest.tm.code (single u+k) q)
        (forest.tm.code (single v+k) q) →
      (∀ i, o i → needs x i ∨ MarkedObservations.member i k) →
      Use M b w z y τ (!p) a u v r o σ →
      Use M b w z y τ p (.arr a c) (forest.tm.code (single u+k) q)
        (forest.tm.code (single v+k) q) (false::r) x σ
  | right {p u v a c r k x σ o : _} :
      Diff p (interp M (.arr a c) σ) x (forest.tm.code k u) (forest.tm.code k v) →
      (interp M a σ).holds o → fits o k →
      Use M b w z y τ p c u v r (call x o) σ →
      Use M b w z y τ p (.arr a c) (forest.tm.code k u)
        (forest.tm.code k v) (true::r) x σ

theorem route (a : Place b w z p t u v r) (h : Diff p (interp (env m U) t σ) x u v) :
    ∃ y τ L, Use (env m U) b w z y τ p t u v r x σ ∧ Boundary m U b w z y τ L := by
  induction a generalizing x σ with
  | here =>
    obtain ⟨L,d⟩ := boundary h
    exact ⟨_,_,_,.here,d⟩
  | @poly p u v a r l _ ih =>
    have c := h
    rw [interp] at c
    cases p
    · obtain ⟨_,_,t,g,f,n⟩ := choiceAt c.1 c.2
      obtain ⟨_,_,_,o,e⟩ := ih (σ:=front _ σ) (x:=atType x _) ⟨f,n⟩
      exact ⟨_,_,_,.poly h t g o,e⟩
    obtain ⟨_,_,t,g,f,n⟩ := choiceAt c.2 c.1
    obtain ⟨_,_,_,o,e⟩ := ih (σ:=front _ σ) (x:=atType x _) ⟨n,f⟩
    exact ⟨_,_,_,.poly h t g o,e⟩
  | @left p u v a c r k q _ ih =>
    have d := h
    rw [interp] at d
    cases p
    · obtain ⟨y,s,g,n⟩ := contra d.1 d.2
      obtain ⟨_,_,_,o,e⟩ := ih (σ:=σ) (x:=y) ⟨n,g⟩
      exact ⟨_,_,_,.left h s o,e⟩
    obtain ⟨y,s,g,n⟩ := contra d.2 d.1
    obtain ⟨_,_,_,o,e⟩ := ih (σ:=σ) (x:=y) ⟨g,n⟩
    exact ⟨_,_,_,.left h s o,e⟩
  | @right p u v a c r k _ ih =>
    have d := h
    rw [interp] at d
    cases p
    · obtain ⟨y,t,g,f,n⟩ := result d.1 d.2
      obtain ⟨_,_,_,o,e⟩ := ih (σ:=σ) (x:=call x y) ⟨f,n⟩
      exact ⟨_,_,_,.right h t g o,e⟩
    obtain ⟨y,t,g,f,n⟩ := result d.2 d.1
    obtain ⟨_,_,_,o,e⟩ := ih (σ:=σ) (x:=call x y) ⟨n,f⟩
    exact ⟨_,_,_,.right h t g o,e⟩

end F17.MarkerChanges
