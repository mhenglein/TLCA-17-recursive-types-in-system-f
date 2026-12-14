import FrontierResearch.TraceSubsets.Dispute

/-! Results for arbitrary sections, plus the two actual
reader controls and the failure of a fixed-label projection. -/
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
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}

structure Challenge (t : Ty) (e : Tm) (f : Node → Node) : Prop where
  clearSlots : ∀ i, EmptyPath.emptyPath (chosen f i)
  head : ∀ i, (chosen f i).1 = i
  baseline : ∀ S, (J wide t).holds (output e (chosen f) S)
  single : ∀ S, (J (narrow (chosen f)) t).holds (output e (chosen f) S) ↔ ∃ i, ¬ S i
  site : Reach (chosen f) true t (output e (chosen f) all)
  common : ∃ v b R, Dispute (chosen f) t base (output e (chosen f) all) v b R ∧
    ¬ R.holds (project v b (output e (chosen f) all)) ∧
    ∀ i, v (chosen f i) ∧ (b (chosen f i)).1 = i ∧
      ¬ project v b (output e (chosen f) (fun j => j ≠ i)) (b (chosen f i))

theorem challenge (a : Embeds 0 (T t) t e d) (g : Select e d f) : Challenge t e f := by
  refine ⟨spine g,headAt g,unrestricted a g,restricted a g,required a g,?_⟩
  obtain ⟨v,b,R,h,u⟩ := failing (σ:=base) (t:=t) (allFail a g)
  obtain ⟨w,c,r⟩ := together h (unrestricted a g _) u
  rw [← r] at u
  exact ⟨w,b,R,c,u,privateReturn a g c.drive u⟩

theorem full (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    let r := CarrierAmplification.Full.decode t d
    (∃ f, Select e r f) ∧ ∀ f, Select e r f → Challenge t e f := by
  have b := CarrierAmplification.Full.split o c h k
  obtain ⟨f,_,u⟩ := ExactResources.embedding forest b
  exact ⟨⟨f,fun p => (u p).1⟩,fun _ => challenge b⟩

theorem needed {L z} (a : atType (probe i) L z) : L (i+2) := by
  obtain ⟨k,h,b⟩ := a
  have l : forest.ty.code k z = forest.ty.code (single (i+2)) (leaf i) := h
  rw [(codeEq forest.ty l).1,fitsOne] at b
  exact b

theorem fixedLabel {X L} (a : (menu m).permits L X) {i j : Nat} {z y}
    (u : atType (probe i) L z) (v : atType (probe j) L y) : i = j :=
  incompatible a (needed u) (needed v)

def keeps (e d : Tm) :=
  (∃ f, Select e d f) ∧ ∀ f, Select e d f → ∀ x, call (closed d) (thin e f x) = x

theorem recovery (h : Embeds 0 s t e d) : keeps e d := by
  obtain ⟨f,_,u⟩ := ExactResources.embedding forest h
  exact ⟨⟨f,fun p => (u p).1⟩,fun _ => restore h⟩

open FiniteSpecialisation in
theorem controls :
    keeps Joint.make Joint.decode ∧ keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨recovery ErasedArguments.joint,recovery Binary.reader,Joint.iterateLaw,Binary.iterateLaw⟩

end F17.TraceSubsets
