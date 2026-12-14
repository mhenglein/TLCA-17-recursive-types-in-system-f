import FrontierResearch.TraceSubsets.Drive

/-! The disputed argument and the separate returns occur
in one spine test. A different failing drive is not needed. -/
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
variable {σ : Assign} {x v : SetD} {b : Node → Node} {R : Test}

inductive Dispute (q : SeqD) :
    Ty → Assign → SetD → SetD → (Node → Node) → Test → Prop where
  | here {s t σ x y v b R : _} :
      sub y (needs x) →
      loses (interp (narrow q) s σ) (interp wide s σ) y →
      Reach q false s y →
      Drive (narrow q) t σ v b R →
      Dispute q (.arr s t) σ x (after forest.tm y v) (b ∘ forest.tm.result) R
  | later {s t σ x y v b R : _} :
      sub y (needs x) →
      (interp (narrow q) s σ).holds y → (interp wide s σ).holds y →
      Dispute q t σ (call x y) v b R →
      Dispute q (.arr s t) σ x (after forest.tm y v) (b ∘ forest.tm.result) R
  | poly {t σ x L X v b R : _} : (narrow q).permits L X →
      Dispute q t (front X σ) (atType x L) v b R →
      Dispute q (.all t) σ x (after forest.ty L v) (b ∘ forest.ty.result) R

theorem Dispute.drive (g : Dispute q t σ x v b R) :
    Drive (narrow q) t σ v b R := by
  induction g with
  | here _ h _ d => exact .arrow h.1 d
  | later _ a _ _ d => exact .arrow a d
  | poly p _ d => exact .poly p d

theorem together (g : Drive (narrow q) t σ v b R)
    (k : (interp wide t σ).holds x) (u : ¬ R.holds (project v b x)) :
    ∃ w, Dispute q t σ x w b R ∧ project w b x = project v b x := by
  induction g generalizing x with
  | var σ i =>
    rw [idProject] at u
    exact False.elim (u k)
  | @arrow s t σ y v b R a d ih =>
    have r : sub (trim x y) (needs x) := fun _ t => t.2
    have n := (interp (narrow q) s σ).smaller (x:=trim x y) (fun _ g => g.1) a
    rw [← push] at u ⊢
    by_cases z : (interp wide s σ).holds (trim x y)
    · rw [interp] at k
      obtain ⟨w,h,e⟩ := ih (k _ z) (by rwa [trimmed])
      exact ⟨_,.later r n z h,by rw [← push,e,trimmed]⟩
    have p : loses (interp (narrow q) s σ) (interp wide s σ) (trim x y) := ⟨n,z⟩
    exact ⟨_,.here r p (locate (p:=false) p) d,by rw [← push];exact congrArg (project v b) (trimmed x y)⟩
  | @poly t σ L X v b R a d ih =>
    rw [interp] at k
    have p : wide.permits L X := a.imp_right fun z => ⟨z.1,trivial⟩
    rw [← push] at u ⊢
    obtain ⟨w,h,e⟩ := ih (k _ _ p) u
    exact ⟨_,.poly a h,by rw [← push,e]⟩

end F17.TraceSubsets
