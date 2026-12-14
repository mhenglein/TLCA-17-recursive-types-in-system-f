import FrontierResearch.TraceSubsets.Thin

/-! The trials carry different labels. The only lost options
are those accepting every proper subset of the selected set,
rejecting the set itself and rejecting each trial. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

abbrev SeqD := Nat → Node
def index (i : Nat) := one (i+2)
noncomputable def guarded (i : Nat) : Node := forest.ty.code (single (i+2)) (leaf i)
noncomputable def probe (i : Nat) := one (guarded i)
def family (q : SeqD) : SetD := fun z => ∃ i, z = q i
def remove (q : SeqD) (j : Nat) : SetD := fun z => ∃ i, i ≠ j ∧ z = q i

def plain (L : SetL) := L = nothing _ ∨ ∃ i, L = index i
def menu (keep : Test → Prop) : Policy where
  permits L X := plain L ∨ L = M ∧ keep X
  all _ := .inl (.inl rfl)

noncomputable def allowedX (q : SeqD) (X : Test) :=
  X.holds (family q) ∨ (∃ z, ¬ family q z ∧ X.holds (one z)) ∨ ∃ i, ¬ X.holds (remove q i)

def wide := menu fun _ => True
noncomputable def narrow (q) := menu (allowedX q)

variable {L : SetL} {m : Test → Prop} {q : SeqD} {X : Test}

theorem atAny (m i X) : (menu m).permits (index i) X := .inl (.inr ⟨i,rfl⟩)

theorem special (h : (menu m).permits L X) (b : L 1) : L = M ∧ m X := by
  rcases h with (rfl|⟨i,rfl⟩)|c
  · exact False.elim b
  · cases b
  exact c

theorem label {i} (h : (menu m).permits L X) (b : L (i+2)) : L = index i := by
  rcases h with (rfl|⟨j,rfl⟩)|⟨rfl,_⟩
  · exact False.elim b
  · cases b;rfl
  cases b

theorem guardedSkip (i) : forest.tm.code 0 (guarded i) = guarded i := by
  have x := congrArg (fun z => forest.ty.code (single (i+2)) z) (bottomTerm i)
  exact x

theorem forbidden (m t) {x} (h : (J (menu m) t).holds x) (i) : ¬ x (guarded i) := by
  induction t generalizing x with
  | var k => exact h _
  | arr a b _ ih =>
    intro e
    unfold J at h;rw [interp] at h
    exact ih (h _ (J (menu m) a).empty) ⟨0,by rwa [guardedSkip],fitsEmpty _⟩
  | all b _ =>
    intro e
    unfold J at h;rw [interp] at h
    have k := h _ _ (atAny m i least)
    have l : front least base = base := by funext i;cases i <;> rfl
    simp only [l] at k
    exact noLeaf _ b k i ⟨single (i+2),e,(fitsOne _ _).mpr rfl⟩

theorem incompatible {L i j} (a : (menu m).permits L X)
    (u : L (i+2)) (v : L (j+2)) : i = j := by
  have g := label a u
  rw [g] at v
  exact (Nat.add_right_cancel (show j+2 = i+2 from v)).symm

end F17.TraceSubsets
