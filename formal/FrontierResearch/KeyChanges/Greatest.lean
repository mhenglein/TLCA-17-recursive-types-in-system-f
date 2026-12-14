import FrontierResearch.KeyChanges.Results

/-! With the background and endpoint fixed the two-key
projection turns passage into inclusion of entire tests. -/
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

def everyNode : SetD := fun _ => True

def liftTest (v : Node) (U : Test) : Test where
  holds X := U.holds (bothKeys v X)
  empty := U.smaller (by rintro _ (⟨_,h|h⟩|⟨_,h⟩) <;> contradiction) U.empty
  smaller h a := U.smaller (more _ h) a

theorem symmetric (v U) : treatsAlike (liftTest v U) := by
  intro S
  exact iff_of_eq (congrArg U.holds (sameImage v S))

def included (R U : Test) := ∀ X, R.holds X → U.holds X

theorem range (U R v) (a : treatsAlike R) :
    sound U R v (key 1) everyNode ↔ included R (liftTest v U) := by
  constructor
  · intro g X l
    by_cases p : X (key 3)
    · have q : R.holds (plus X (key 3)) :=
        R.smaller (by rintro _ (c|rfl);exact c;exact p) l
      apply U.smaller _ (g _ ((a X).mpr q))
      rintro _ (⟨d,_⟩|⟨d,w⟩)
      · exact .inl ⟨d,.inr rfl⟩
      exact .inr ⟨d,trivial,.inl w⟩
    apply U.smaller _ (g _ l)
    rintro _ (⟨d,b⟩|⟨d,w⟩)
    · exact .inl ⟨d,b.resolve_right p⟩
    exact .inr ⟨d,trivial,w⟩
  intro g X l
  apply U.smaller _ (g X l)
  rintro _ (⟨d,w⟩|⟨d,_,w⟩)
  · exact .inl ⟨d,.inl w⟩
  exact .inr ⟨d,w⟩

noncomputable def keysFor (v : Node) (S : SetD) : SetD :=
  fun z => (S v ∧ z = key 1) ∨ ∃ i, i ≠ v ∧ S i ∧ z = tag i

theorem onto (v S) : bothKeys v (keysFor v S) = S := by
  funext i
  apply propext
  constructor
  · rintro (⟨rfl,a|b⟩|⟨_,⟨_,e⟩|⟨j,_,w,e⟩⟩)
    · rcases a with ⟨p,_⟩|⟨z,_,_,e⟩
      · exact p
      exact False.elim (notTag _ _ e)
    · rcases b with ⟨p,_⟩|⟨z,_,_,e⟩
      · exact p
      exact False.elim (notTag _ _ e)
    · exact False.elim (notTag _ _ e.symm)
    exact LocalCharges.inj e ▸ w
  intro h
  by_cases n : i = v
  · subst i;exact .inl ⟨rfl,.inl (.inl ⟨h,rfl⟩)⟩
  exact .inr ⟨n,.inr ⟨i,n,h,rfl⟩⟩

theorem reflects (U R v) : included (liftTest v R) (liftTest v U) ↔ included R U := by
  constructor
  · intro h X l
    have q : R.holds (bothKeys v (keysFor v X)) → U.holds (bothKeys v (keysFor v X)) :=
      h (keysFor v X)
    rw [onto] at q
    exact q l
  exact fun h _ => h _

theorem greatest (h : Match t e d v q z z' k w r) (s : Select e d f) (m R) :
    let U := J (outer m (liftTest v R)) t
    let b := included R (J m t)
    (U.holds (stage t e f v everyNode z) ↔ b) ∧
      (U.holds (stage t e f v everyNode z') ↔ b) := by
  have i := h.agreement _ s m everyNode _ (symmetric v R)
  have j := (range (J m t) _ _ (symmetric v R)).trans (reflects _ _ _)
  exact ⟨i.1.trans j,i.2.trans j⟩

end F17.KeyChanges
