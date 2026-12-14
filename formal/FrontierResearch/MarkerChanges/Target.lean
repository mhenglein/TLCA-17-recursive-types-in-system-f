import FrontierResearch.MarkerChanges.Move

/-! Fix one path and retain its raw demands. The policy and
outer assignments need not be chosen until after the path. -/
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


theorem withLabel (L : SetL) : low (plus L 1) = low L := by
  funext i;apply propext
  change L (2*i) ∨ 2*i = 1 ↔ L (2*i)
  rw [or_iff_left (show 2*i ≠ 1 by omega)]

theorem fitLabel {i : Nat} : fits L (single i+w) ↔ L i ∧ fits L w := by
  rw [fits,addSupply]
  simp only [oneSupply]
  constructor
  · rintro ⟨a,b,h,k,_⟩
    cases a;cases b;exact ⟨h.1,k⟩
  rintro ⟨h,k⟩;exact ⟨0,0,⟨h,rfl⟩,k,rfl⟩

structure Boundary (m : Policy) (U : Test) (b : Ty) (w : Bag Nat)
    (z : Node) (x : SetD) (σ : Assign) (L : SetL) : Prop where
  permitted : (env m U).permits L U
  req : fits L w
  includes : L 3
  excludes : ¬ L 1
  old : (interp (env m U) b (front U σ)).holds (atType x L)
  bad : ¬ (interp (env m U) b (front U σ)).holds (plus (atType x L) z)
  other : ∀ X, outside U X →
    (interp (env m U) b (front X σ)).holds (plus (atType x L) z)

theorem boundary
    (h : Diff false (interp (env m U) (.all b) σ) x
      (forest.ty.code (single 1+w) z) (forest.ty.code (single 3+w) z)) :
    ∃ L, Boundary m U b w z x σ L := by
  rw [interp] at h
  obtain ⟨g,n⟩ := (show _ ∧ _ from h)
  obtain ⟨L,o⟩ := Classical.not_forall.mp n
  obtain ⟨X,q⟩ := Classical.not_forall.mp o
  obtain ⟨a,f⟩ := Classical.not_imp.mp q
  have d := (interp _ _ _).smaller (fewer (smallerPlus x _)) (g _ _ a)
  have i := necessary d f
  obtain ⟨l,s⟩ := fitLabel.mp i
  unfold atType at f
  rw [ext i] at f
  obtain ⟨c,r⟩ := a.2 (.inr l)
  have other (P) (p : outside U P) :
      (interp (env m U) b (front P σ)).holds (plus (atType x L) z) := by
    have t : (env m U).permits (plus L 1) P := by
      have y := (withLabel L).trans c
      exact ⟨by rw [y];apply m.all,fun _ => ⟨y,.inl p⟩⟩
    have v := g _ _ t
    have u : fits (plus L 1) (single 1+w) := fitLabel.mpr ⟨.inr rfl,
      (fitsMembers _ _).mpr (fun _ d => .inl ((fitsMembers _ _).mp s _ d))⟩
    unfold atType at v
    rw [ext u] at v
    apply (interp _ _ _).smaller _ v
    rintro _ (⟨k,h,e⟩|rfl)
    · exact .inl ⟨_,h,(fitsMembers _ _).mpr
        (fun _ q => .inl ((fitsMembers _ _).mp e _ q))⟩
    exact .inr rfl
  obtain ⟨e,rfl⟩ := r.resolve_left (fun p => f (other _ p))
  exact ⟨_,a,s,l,e,d,f,other⟩

end F17.MarkerChanges
