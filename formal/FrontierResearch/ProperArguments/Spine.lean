import FrontierResearch.ProperArguments.Menu

/-! Freeze actual arguments and labels, forgetting even the
terminal candidate. Only arrow domains use type interpretation. -/
namespace F17.ProperArguments
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project after)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
open ChildChoices (up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}

inductive Frame : Ty → Type where
  | done (i : Nat) : Frame (.var i)
  | arrow {a b : Ty} (y : SetD) (r : Frame b) : Frame (.arr a b)
  | poly {b : Ty} (A : SetL) (r : Frame b) : Frame (.all b)

noncomputable def checks (m : Policy) : {t : Ty} → Frame t → Assign → SetD → Prop
  | _, .done i, σ, x => ¬ (σ i).holds x
  | _, .arrow (a:=a) y r, σ, x => (interp m a σ).holds y ∧ checks m r σ (call x y)
  | _, .poly A r, σ, x => ∃ X, m.permits A X ∧ checks m r (front X σ) (atType x A)

noncomputable def focused : {t : Ty} → Frame t → SetD → Prop
  | _, .done _, _ => True
  | _, .arrow y r, x => sub y (needs x) ∧ focused r (call x y)
  | _, .poly A r, x => focused r (atType x A)

variable {r : Frame t}

theorem rejects (h : checks m r σ x) : ¬ (interp m t σ).holds x := by
  induction r generalizing σ x with
  | done => exact h
  | arrow _ _ ih =>
    intro a
    exact ih h.2 (a _ h.1)
  | poly _ _ ih =>
    intro a
    obtain ⟨X,k,d⟩ := h
    exact ih d (a _ _ k)

theorem extract (h : ¬ (interp m t σ).holds x) :
    ∃ r : Frame t, focused r x ∧ checks m r σ x := by
  induction t generalizing x σ with
  | var i => exact ⟨.done i,trivial,h⟩
  | arr a t _ ih =>
    rw [interp] at h
    obtain ⟨y,p⟩ := Classical.not_forall.mp h
    obtain ⟨g,k⟩ := Classical.not_imp.mp p
    have u := (interp m a σ).smaller (x:=trim x y) (fun _ e => e.1) g
    obtain ⟨r,l,d⟩ := ih (σ:=σ) (x:=call x (trim x y)) (by rwa [trimmed])
    exact ⟨.arrow (trim x y) r,⟨fun _ e => e.2,l⟩,u,d⟩
  | all t ih =>
    rw [interp] at h
    obtain ⟨A,p⟩ := Classical.not_forall.mp h
    obtain ⟨X,q⟩ := Classical.not_forall.mp p
    obtain ⟨k,b⟩ := Classical.not_imp.mp q
    obtain ⟨r,l,d⟩ := ih b
    exact ⟨.poly A r,l,X,k,d⟩

def extendsMenu (K L : Test → Prop) := ∀ X, K X → L X

theorem extendLabel {A} (e : extendsMenu K L)
    (h : (menu m K).permits A X) : (menu m L).permits A X :=
  ⟨h.1,fun p => ⟨(h.2 p).1,e _ (h.2 p).2⟩⟩

inductive Uses : {t : Ty} → Frame t → Ty → SetD → Prop where
  | here {a b y} {r : Frame b} : Uses (.arrow (a:=a) y r) a y
  | later {a b x z s} {r : Frame b} : Uses r s z → Uses (.arrow (a:=a) x r) s z
  | poly {b A z s} {r : Frame b} : Uses r s z → Uses (.poly A r) s z

theorem changed (e : extendsMenu K L) (p : checks (menu m K) r σ x)
    (q : ¬ checks (menu m L) r σ x) :
    ∃ s y τ, Uses r s y ∧ loses (interp (menu m K) s τ) (interp (menu m L) s τ) y := by
  induction r generalizing σ x with
  | done => exact False.elim (q p)
  | @arrow a b y r ih =>
    by_cases h : (interp (menu m L) a σ).holds y
    · obtain ⟨s,z,τ,u,k⟩ := ih p.2 (fun d => q ⟨h,d⟩)
      exact ⟨s,z,τ,.later u,k⟩
    exact ⟨a,y,σ,.here,p.1,h⟩
  | poly A r ih =>
    obtain ⟨X,k,h⟩ := p
    obtain ⟨s,z,τ,u,g⟩ := ih h (fun d => q ⟨X,extendLabel e k,d⟩)
    exact ⟨s,z,τ,.poly u,g⟩

end F17.ProperArguments
