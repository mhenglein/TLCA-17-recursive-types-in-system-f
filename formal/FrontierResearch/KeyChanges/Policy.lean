import FrontierResearch.KeyChanges.Forced

/-! One odd marker selects an independently prescribed
predicate. On the doubled tokens every old choice survives. -/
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
open ChildChoices (pushSet rename copy up low plain plainLow typeCopy applyCopy pull point below)
open ProperArguments (room Rows several offers keyEq)
open TraceSubsets (Select thin)
variable {f : Node → Node} {i : Nat} {B : Rows}


def restrict (m : Policy) (i : Nat) (K : Test → Prop) : Policy where
  permits L X := m.permits (low L) X ∧ (L i → K X)
  all X := ⟨m.all X,fun h => False.elim h⟩

theorem granted {K} (m : Policy) (a : K U) {i} (o : ∀ n, i ≠ 2*n) :
    (restrict m i K).permits (SuccessorStep.one i) U := by
  have l : low (SuccessorStep.one i) = ExactResources.nothing _ := by
    funext j;exact propext (iff_false_intro (o j).symm)
  exact ⟨by rw [l];apply m.all,fun _ => a⟩

theorem independent (m j K t σ x) (o : ∀ n, j ≠ 2*n) :
    (interp (restrict m j K) t σ).holds (up t x) ↔ (interp m t σ).holds x := by
  induction t generalizing σ x with
  | var i =>
    have h : up (.var i) x = x := by
      funext z;simp [up,pushSet,copy,rename]
    rw [h,interp,interp]
  | arr a b i j =>
    rw [interp,interp]
    constructor
    · intro h u g
      have v := h _ ((i σ _).mpr g)
      rw [applyCopy,pull] at v
      exact (j σ _).mp v
    intro h y g
    rw [applyCopy,j]
    have v : sub (up a (fun z => y (copy a z))) y := by
      rintro _ ⟨z,p,rfl⟩
      exact p
    exact h _ ((i _ _).mp ((interp _ _ _).smaller v g))
  | all a i =>
    rw [interp,interp]
    constructor
    · intro h L X g
      have a : (restrict m j K).permits (plain L) X :=
        ⟨by rwa [plainLow],fun ⟨n,_,v⟩ => False.elim (o n v)⟩
      have w := h _ _ a
      rw [typeCopy,plainLow] at w
      exact (i _ _).mp w
    intro h L X g
    rw [typeCopy,i]
    exact h _ _ g.1



def mid (m : Policy) := restrict m 5 offers

def outer (m : Policy) (U : Test) := restrict m 3 (fun X => X = U)

theorem memberOf {L} (f : fits (fun n => n = 3) w) (n : w ≠ 0)
    (p : (outer m U).permits L R) (k : fits L w) : R = U := by
  obtain ⟨l,rfl⟩ := listRep w
  cases l with
  | nil => exact False.elim (n rfl)
  | cons x l =>
    rw [ExactResources.fitsAt,List.forall_mem_cons] at f k
    exact p.2 (f.1 ▸ k.1)

end F17.KeyChanges
