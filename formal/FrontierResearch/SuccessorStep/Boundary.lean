import FrontierResearch.SuccessorStep.Fragments

/-! The policy difference alone can occur with no recursive
type or constructor. Here the parameter of the policy is
exactly the separating value. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

namespace Small

def shape : Ty := .all (.arr (.all (.arr (.arr (.var 0) (.var 1)) (.var 1))) (.var 0))

noncomputable def request (x : Node) (i : Nat) : Node :=
  forest.ty.code (single 1) (ask forest (ask forest x (leaf 0)) (leaf (i+1)))
noncomputable def entry (x : Node) (i : Nat) : Node :=
  forest.ty.code 0 (ask forest (request x i) (leaf (i+1)))

noncomputable def check : Nat → Node
  | 0 => entry (leaf 0) 1
  | i+1 => leaf i

noncomputable def value : SetD := fun z => ∃ i, z = entry (check i) i
noncomputable def reader : SetD := fun z => ∃ i, z = request (check i) i

noncomputable def fn : SetD := fun z => ∃ i, z = ask forest (check i) (leaf 0)

noncomputable def use (m : Policy) (A : Test) :=
  allT m (fun X => arr (arr X A) A)

theorem shapeJ (m) : J m shape = allT m (fun A => arr (use m A) A) := by
  simp only [J,shape,interp];rfl

theorem owner : (J baseline shape).holds value := by
  rw [shapeJ]
  intro L Y _ g h
  have f : (arr least Y).holds fn := by
    intro x e
    apply Y.smaller _ Y.empty
    rintro z ⟨k,⟨i,t⟩,b⟩
    have a := (codeEq forest.tm t).1
    rw [a,fitsOne] at b
    exact e _ b
  apply Y.smaller _ (h M least (.inr rfl) fn f)
  rintro z ⟨k,⟨l,⟨i,t⟩,_⟩,b⟩
  obtain ⟨j,r⟩ := codeEq forest.tm (codeEq forest.ty t).2
  rw [j,fitsOne] at b
  rw [r]
  exact ⟨single (ask forest (check i) (leaf 0)),⟨single 1,b,(fitsOne _ _).mpr rfl⟩,
    (fitsOne _ _).mpr ⟨i,rfl⟩⟩

theorem tested (X : Test) (h : (filtered value).permits M X) :
    ∃ i, X.holds (one (check i)) := by
  rcases mark h rfl with e|⟨i,u⟩
  · refine ⟨0,X.smaller ?_ e⟩
    intro z g
    rw [show z = check 0 from g];exact ⟨1,rfl⟩
  exact ⟨i+1,u⟩

/-- Zero is forbidden, and at least one successor must be absent. -/
def restricted : Test where
  holds x := (¬ ∀ i, x (leaf (i+1))) ∧ ¬ x (leaf 0)
  empty := ⟨fun a => a 0,id⟩
  smaller e h := ⟨fun u => h.1 (fun i => e _ (u i)),fun g => h.2 (e _ g)⟩

theorem responds {L f z} (a : call (atType reader L) f z) :
    L 1 ∧ ∃ i, z = leaf (i+1) ∧ f (ask forest (check i) (leaf 0)) := by
  obtain ⟨k,⟨l,⟨i,q⟩,d⟩,e⟩ := a
  obtain ⟨c,b⟩ := codeEq forest.ty q
  obtain ⟨r,h⟩ := codeEq forest.tm b
  rw [c,fitsOne] at d
  rw [r,fitsOne] at e
  exact ⟨d,i,h,e⟩

theorem legalReader : (use (filtered value) restricted).holds reader := by
  intro L X a f h
  constructor
  · intro all
    have u := (responds (all 0)).1
    have e : L = M := by
      rcases a with rfl|q
      · exact False.elim u
      exact q.1
    subst L
    obtain ⟨i,p⟩ := tested X a
    obtain ⟨j,c,b⟩ := (responds (all i)).2
    cases c
    exact (h _ p).2 ⟨single (check i),b,(fitsOne _ _).mpr rfl⟩
  intro k
  obtain ⟨_,c,_⟩ := (responds k).2
  cases c

theorem rejects : ¬ (J (filtered value) shape).holds value := by
  rw [shapeJ]
  intro h
  apply (h _ _ ((filtered value).all restricted) _ legalReader).1
  intro i
  exact ⟨single (request (check i) i),⟨0,⟨i,rfl⟩,fitsEmpty _⟩,
    (fitsOne _ _).mpr ⟨i,rfl⟩⟩

theorem samePattern :
    (J baseline shape).holds value ∧ ¬ (J (filtered value) shape).holds value ∧
    Reach value true shape value ∧
    ∀ x, sub x value → finite x → (J (filtered value) shape).holds x :=
  ⟨owner,rejects,locate (σ:=base) ⟨owner,rejects⟩,
    fun _ g e => (finiteSame e _ base _).mp ((J baseline shape).smaller g owner)⟩

end Small

end F17.SuccessorStep
