import FrontierResearch.ProperArguments.Restriction

/-! The minimum uses only proper domain judgments. The
single occurrence conclusion still uses a supplied test. -/
namespace F17.ProperArguments
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project after)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
open ChildChoices (up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}
variable {r : Frame t}
open ChildChoices (test below)

variable {p : Bool}
open ChildChoices (stamp inject Matrix targets source gate entry markAt)

variable {b u : Ty} {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows}

def projections (m : Policy) (t : Ty) (f : Node → Node) (W : SetD)
    (ρ : Nat → Nat) (Y : Rows) :=
  ∀ i, sub (row t f W (ρ i)) (Y i) ∧ ¬ (J m t).holds (row t f W (ρ i)) ∧
    (minimal (J m t) (Y i) → row t f W (ρ i) = Y i)

structure Single (m : Policy) (t : Ty) (e : Tm) (f : Node → Node)
    (u : Ty) (j : Nat) (τ : Assign) (y : SetD) (ρ : Nat → Nat) (r : Address)
    (ambient : Policy := outer m t) : Prop where
  place : r ∈ addresses u
  separate : Function.Injective ρ
  admits : (interp ambient u (add j (J (several m) t) τ)).holds y
  criterion : ∀ Y : Rows, (∃ i, (J m t).holds (Y i)) ↔ ∀ Z : Rows, (∀ i, Z (ρ i) = Y i) →
    (interp ambient u (add j (widen m t e f Z) τ)).holds y
  along : ∀ Y, allBad (J m t) Y → ∃ Z W, (∀ i, Z (ρ i) = Y i) ∧
    Guided ambient W j false u r (add j (widen m t e f Z) τ)
      (add j (J (several m) t) τ) y ∧
    sub W (pack t e f Z) ∧ ¬ (J (several m) t).holds W ∧ projections m t f W ρ Y

theorem singleRuleAt {ambient : Policy} (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : recordAt ambient m t e f b k σ x ρ) {r : Address} (c : r ∈ addresses b)
    (p : spans (J m t) (atAddressIn ambient m t e f b k σ x r) ρ) : Single m t e f b k σ x ρ r ambient := by
  refine ⟨c,distinctAt h,h.1,streamTestAt a g h,?_⟩
  intro Y u
  obtain ⟨Z,z,W,w⟩ := p Y u
  obtain ⟨v,n⟩ := (guidedFacts w).2.1
  rw [addSame] at v n
  have s := Or.resolve_left v n
  refine ⟨Z,W,z,w,s,n,fun i => ?_⟩
  obtain ⟨r,l⟩ := badProjection a g s n (ρ i)
  rw [z] at r
  exact ⟨r,l,fun q => q.2 _ r l⟩

theorem singleRule (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : recorded m t e f b k σ x ρ) {r : Address} (c : r ∈ addresses b)
    (p : spans (J m t) (atAddress m t e f b k σ x r) ρ) : Single m t e f b k σ x ρ r :=
  singleRuleAt a g h c p

theorem inner (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Site (several m) (J (several m) t) b x σ) :
    ∃ u j τ y φ r, AtArgument (outer m t) (J (several m) t) u j τ y b 0 σ x ∧
      Single m t e f u j τ y φ r := by
  obtain ⟨u,j,τ,y,ρ,k,h⟩ := fromSite a g h
  obtain ⟨r,c,φ,w,p⟩ := common h
  exact ⟨u,j,τ,y,φ,r,k,singleRule a g w c p⟩

theorem escape (a : Embeds 0 (T t) t e d) (g : Select e d f) (m) :
    let U := J (several m) t
    Single m t e f simple 0 (given U) mirror id [false] := by
  obtain ⟨h,p⟩ := imitateStream a g m
  exact singleRule a g h (by simp [simple,addresses]) p

structure Requirement (t : Ty) (e d : Tm) : Prop where
  hasSelector : ∃ f, Select e d f
  solution : ∀ f, Select e d f → ∀ m,
    ∃ r : Frame t, focused r (test t e f) ∧
      greatest (possible m r (test t e f)) (outside (J m t)) ∧
      minimum (accepts m r (test t e f)) (J m t) ∧
      ∃ s y, Uses r s y ∧ maximum (breaks m (outside (J m t)) s y) (J m t) ∧
        Reach m (J m t) false s y
  streams : ∀ f, Select e d f → ∀ m Y,
    (J (several m) t).holds (pack t e f Y) ↔ ∃ i, (J m t).holds (Y i)
  one : ∀ f, Select e d f → ∀ m b x σ, Site (several m) (J (several m) t) b x σ →
    ∃ u j τ y φ r, AtArgument (outer m t) (J (several m) t) u j τ y b 0 σ x ∧
      Single m t e f u j τ y φ r

theorem split (a : Embeds 0 (T t) t e d) : Requirement t e d := by
  obtain ⟨f,_,k⟩ := ExactResources.embedding forest a
  refine ⟨⟨f,fun w => (k w).1⟩,?_,fun _ g => disjunction a g,
    fun _ g _ _ _ _ => inner a g⟩
  intro f g m
  obtain ⟨r,w,h⟩ := witness a g m
  exact ⟨r,w,h,leastSolution h,oneSite h⟩

theorem recursion (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    Requirement t e (CarrierAmplification.Full.decode t d) :=
  split (CarrierAmplification.Full.split o c h k)

def transfer (s t : Ty) (e d : Tm) :=
  ∀ f, Select e d f → ∀ m K Y,
    (J (menu (several m) K) t).holds (pack s e f Y) ↔
      (J (menu (several m) K) s).holds (entries s Y)

open FiniteSpecialisation in
theorem controls :
    transfer (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    transfer (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨fun _ g _ _ _ => TraceSubsets.preserved ErasedArguments.joint g _ _,
   fun _ g _ _ _ => TraceSubsets.preserved Binary.reader g _ _,TraceSubsets.controls⟩

end F17.ProperArguments
