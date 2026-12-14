import FrontierResearch.SuccessorStep.Boundary

/-! The actual encoded value and the contrast with removing
the first argument of the step. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

def Pattern (t) (v) :=
  (J baseline t).holds v ∧ ¬ (J (filtered v) t).holds v ∧
    Reach v true t v ∧ ∀ x, sub x v → finite x → (J (filtered v) t).holds x

theorem splitPattern {e r} (a : Embeds 0 (T t) t e r) :
    Pattern t (encoded e r) :=
  ⟨ordinary a,fails a,required a,fun _ => allParts a⟩

theorem full {e r} (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (l : Algebra.Law t e r) :
    Pattern t (encoded e (CarrierAmplification.Full.decode t r)) :=
  splitPattern (CarrierAmplification.Full.split o c h l)

noncomputable def iteratorStep (m : Policy) (Y : Test) :=
  allT m (fun X => arr (arr X Y) (arr (payload m X) Y))

noncomputable def bare (v : SetD) : SetD := fun z =>
  ∃ k, step v (forest.ty.code (forest.ty.arg z) (forest.tm.code k (forest.ty.result z)))

noncomputable def send (z : Node) : SetD := fun b => ∃ i, b = ask forest z (leaf i)

theorem withoutFirst {v} (h : Pattern t v) :
    ¬ (iteratorStep (filtered v) answer).holds (bare v) := by
  obtain ⟨z,c⟩ : ∃ z, v z := by
    apply Classical.byContradiction
    intro a
    exact h.2.1 ((J (filtered v) t).smaller (fun z p => False.elim (a ⟨z,p⟩)) (J _ _).empty)
  intro u
  let X := enlarge least (trial 0)
  have m : (filtered v).permits M X := .inr ⟨rfl,.inr ⟨0,.inr (fun _ a => a)⟩⟩
  have ok : (arr X answer).holds (send z) := by
    intro x g d
    obtain ⟨k,⟨i,b⟩,w⟩ := d 0
    rw [(codeEq forest.tm b).1,fitsOne] at w
    rcases g with e|e
    · exact e z w
    have l : z = leaf 0 := e _ w
    exact noLeaf _ t h.1 0 (l ▸ c)
  apply u _ _ m _ ok _ (payload _ X).empty
  intro i
  have p : out (step v) M ident (send z) (nothing _) (leaf i) := by
    apply output.mpr
    refine ⟨rfl,?_⟩
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      right
      exact ⟨i,rfl,by rw [idAt];rfl, single z,⟨i,rfl⟩,(fitsOne _ _).mpr c⟩
  obtain ⟨b,⟨k,⟨l,⟨j,d,f⟩,_⟩,s⟩,y⟩ := p
  refine ⟨b,⟨k,⟨j,⟨l,?_⟩,f⟩,s⟩,y⟩
  rwa [forest.ty.left,forest.ty.right]

open FiniteSpecialisation in
theorem controls :
    (∀ x, call (closed Joint.decode) (call (closed Joint.make) x) = x) ∧
    (∀ x, call (closed Binary.decode) (call (closed Binary.make) x) = x) ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨inverse ErasedArguments.joint,inverse Binary.reader,Joint.iterateLaw,Binary.iterateLaw⟩

end F17.SuccessorStep
