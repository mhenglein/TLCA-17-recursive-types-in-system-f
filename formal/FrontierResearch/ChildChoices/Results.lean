import FrontierResearch.ChildChoices.Joint
import FrontierResearch.ChildChoices.Canonical

/-! Necessary conditions for the full law and controls. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
variable {m : Policy} {X U : Test} {K : Test → Prop} {x y z : Node}
variable {e d : Tm} {f : Node → Node}
variable {B C : Matrix} {r : Node → Node}

variable {v : SetD} {b : Node → Node} {R : Test} {S Y : SetD}
open TraceSubsets (passed sameName inside monotone)

open ExactResources (trace)
noncomputable def forget (t : Ty) : SetD := fun z =>
  ∃ k, gates t diag (forest.ty.code (forest.ty.arg z)
    (forest.tm.code k (forest.ty.result z)))

theorem noMap (m t) : ¬ (iteratorStep (narrow m t) missing).holds (forget t) := by
  intro h
  have k : (narrow m t).permits (markers every) (below (trial 0)) := by
    refine permits (fun _ => ⟨trial 0,fun u => noLeaf _ t u 0 rfl,fun _ p => p⟩) _
  apply h _ _ k _ (arr _ _).empty _ (payload _ _).empty
  intro i
  refine ⟨0,⟨0,⟨single (markAt i),⟨single (point t i i),i,i,rfl,?_⟩,
    (fitsOne _ _).mpr (mark.mpr trivial)⟩,fitsEmpty _⟩,fitsEmpty _⟩
  rw [forest.ty.left,forest.ty.right];rfl

def transfer (s t : Ty) (e d : Tm) :=
  ∀ f, Select e d f → ∀ m K B,
    (J (menu m K) t).holds (thin e f (input s B)) ↔
      (J (menu m K) s).holds (input s B)

open FiniteSpecialisation in
theorem controls :
    transfer (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    transfer (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨fun _ g _ _ _ => TraceSubsets.preserved ErasedArguments.joint g _ _,
   fun _ g _ _ _ => TraceSubsets.preserved Binary.reader g _ _,TraceSubsets.controls⟩

structure Requirement (t : Ty) (e d : Tm) : Prop where
  hasSelector : ∃ f, Select e d f
  criterion : ∀ m B,
    ¬ (J (narrow m t) t).holds (call (closed e) (input t B)) ↔
      ∃ r, picks B r ∧ reflects (J m t) r
  universal : ∀ f, Select e d f → ∀ m,
    ∃ v b R, Drive (narrow m t) t base v b R ∧ ¬ R.holds (project v b (test t e f)) ∧
      (∀ B, (∀ x, responds t e f v b B x) → ∃ r, picks B r ∧ reflects (J m t) r) ∧
      ∀ Y, sub Y (expand t e f v b Y) ∧
        ((J m t).holds (expand t e f v b Y) ↔ (J m t).holds Y)
  independent : ∀ f, Select e d f → ∀ m Y,
    (J m t).holds (readBack t e f Y) ↔ (J m t).holds Y
  dependence : ∀ z, trace forest e d (sample t) z → ∀ i j : Key, i ≠ j →
    belowSpine (mixed (exchange t i i) (exchange t i j) (exchange t j i) (exchange t j j)) t z

theorem split (o : t.ok 0) (a : Embeds 0 (T t) t e d) : Requirement t e d := by
  obtain ⟨f,_,k⟩ := ExactResources.embedding forest a
  refine ⟨⟨f,fun w => (k w).1⟩,actualAt a,?_,fun _ p => ChildChoices.universal a p,fun _ p _ _ w => joint o a p w⟩
  intro f g m
  obtain ⟨v,b,R,h,u⟩ := failing a g m
  exact ⟨v,b,R,h,u,fun _ => cover a g h u,
    fun Y => ⟨expanded a g h u Y,preserve a g h u Y⟩⟩

theorem recursion (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    Requirement t e (CarrierAmplification.Full.decode t d) :=
  split o (CarrierAmplification.Full.split o c h k)

end F17.ChildChoices
