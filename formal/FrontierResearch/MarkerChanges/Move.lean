import FrontierResearch.MarkerChanges.Signals

/-! Propagate a disagreement confined to a single token.
On a left step keep only real demands from the failing side. -/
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


theorem ext {w : Slot A Node} {k : Bag A} {h : A → Prop}
    (e : fits h k) (x : SetD) (u) :
    run w (plus x (w.code k u)) h = plus (run w x h) u := by
  funext z;apply propext
  constructor
  · rintro ⟨l,(p|p),q⟩
    · exact .inl ⟨_,p,q⟩
    exact .inr (codeEq w p).2
  rintro (⟨l,p,q⟩|rfl)
  · exact ⟨_,.inl p,q⟩
  exact ⟨_,.inr rfl,e⟩

theorem necessary {w : Slot A Node} {k : Bag A} {h : A → Prop}
    (g : X.holds (run w x h)) (n : ¬ X.holds (run w (plus x (w.code k u)) h)) :
    fits h k := by
  apply Classical.byContradiction
  intro c
  apply n
  apply X.smaller _ g
  rintro z ⟨l,(a|a),b⟩
  · exact ⟨_,a,b⟩
  exact False.elim (c (by rwa [← (codeEq w a).1]))

theorem smallerPlus (x : A → Prop) (u) : sub x (plus x u) := fun _ => Or.inl

theorem contra {x : SetD}
    (h : (arr U V).holds (plus x (forest.tm.code (single u + k) z)))
    (n : ¬ (arr U V).holds (plus x (forest.tm.code (single v + k) z))) :
    ∃ y, (∀ q, y q → needs x q ∨ MarkedObservations.member q k) ∧
      U.holds (plus y v) ∧ ¬ U.holds (plus y u) := by
  obtain ⟨o,l⟩ := Classical.not_forall.mp n
  obtain ⟨r,w⟩ := Classical.not_imp.mp l
  let y := trim (plus x (forest.tm.code (single v+k) z)) o
  have c : U.holds y := U.smaller (fun _ a => a.1) r
  have b : ¬ V.holds (call (plus x (forest.tm.code (single v+k) z)) y) := by
    unfold y;rwa [trimmed]
  have a := necessary (V.smaller (fewer (smallerPlus x _)) (h _ c)) b
  obtain ⟨j,m⟩ := consFits.mp a
  let w : SetD := fun q => y q ∧ (needs x q ∨ MarkedObservations.member q k)
  refine ⟨w,fun _ q => q.2,U.smaller ?_ c,?_⟩
  · rintro _ (p|rfl)
    · exact p.1
    exact j
  intro q
  apply b
  apply V.smaller _ (h _ q)
  have d : fits (plus w u) (single u+k) := consFits.mpr ⟨.inr rfl,
    (fitsMembers _ _).mpr (fun _ a => .inl ⟨(fitsMembers _ _).mp m _ a,.inr a⟩)⟩
  unfold call
  rw [ext a,ext d]
  rintro _ (p|rfl)
  · change call x y _ at p
    rw [← trimmed x y] at p
    exact .inl (monotone (fun _ s => Or.inl ⟨s.1,.inl s.2⟩) _ _ p)
  exact .inr rfl

theorem result {x : SetD}
    (h : (arr U V).holds (plus x (forest.tm.code k u)))
    (n : ¬ (arr U V).holds (plus x (forest.tm.code k v))) :
    ∃ y, U.holds y ∧ fits y k ∧ V.holds (plus (call x y) u) ∧
      ¬ V.holds (plus (call x y) v) := by
  obtain ⟨o,l⟩ := Classical.not_forall.mp n
  obtain ⟨r,w⟩ := Classical.not_imp.mp l
  have c := h _ r
  have a := necessary (V.smaller (fewer (smallerPlus x _)) c) w
  unfold call at c w
  rw [ext a] at c w
  exact ⟨_,r,a,c,w⟩

theorem choiceAt {P : Test → Test}
    (h : (allT m P).holds (plus x (forest.ty.code w u)))
    (n : ¬ (allT m P).holds (plus x (forest.ty.code w v))) :
    ∃ L X, m.permits L X ∧ fits L w ∧ (P X).holds (plus (atType x L) u) ∧
      ¬ (P X).holds (plus (atType x L) v) := by
  obtain ⟨L,o⟩ := Classical.not_forall.mp n
  obtain ⟨X,p⟩ := Classical.not_forall.mp o
  obtain ⟨r,f⟩ := Classical.not_imp.mp p
  have c := h _ _ r
  have a := necessary ((P X).smaller (fewer (smallerPlus x _)) c) f
  unfold atType at c f
  rw [ext a] at c f
  exact ⟨_,_,r,a,c,f⟩

end F17.MarkerChanges
