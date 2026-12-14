import FrontierResearch.TraceSubsets.Heads

/-! Choose a single failing spine test. Every selected token
passes through this same test, with different return heads. -/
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

def project (enabled : SetD) (nextToken : Node → Node) (x : SetD) : SetD :=
  fun z => ∃ u, x u ∧ enabled u ∧ nextToken u = z

def after (w : Slot A Node) (x : Pred A) (v : SetD) : SetD :=
  fun u => fits x (w.arg u) ∧ v (w.result u)

theorem push (w : Slot A Node) (x : Pred A) (v : SetD) (b y) :
    project v b (run w y x) = project (after w x v) (b ∘ w.result) y := by
  funext z;apply propext
  constructor
  · rintro ⟨u,⟨k,d,a⟩,e,r⟩
    exact ⟨_,d,⟨by rwa [w.left],by rwa [w.right]⟩,by rwa [Function.comp_apply,w.right]⟩
  rintro ⟨u,d,⟨a,e⟩,r⟩
  exact ⟨_,⟨_,by rwa [w.eta],a⟩,e,r⟩

inductive Drive (l : Policy) : Ty → Assign → SetD → (Node → Node) → Test → Prop where
  | var (σ i) : Drive l (.var i) σ (fun _ => True) id (σ i)
  | arrow {s t σ x v b R : _} : (interp l s σ).holds x → Drive l t σ v b R →
      Drive l (.arr s t) σ (after forest.tm x v) (b ∘ forest.tm.result) R
  | poly {t σ L X v b R : _} : l.permits L X → Drive l t (front X σ) v b R →
      Drive l (.all t) σ (after forest.ty L v) (b ∘ forest.ty.result) R

variable {l : Policy} {σ : Assign} {v x : SetD} {b : Node → Node} {R : Test}

theorem sameName (h : Drive l t σ v b R) (z) : (b z).1 = z.1 := by
  induction h generalizing z with
  | var => rfl
  | arrow _ _ ih => exact ih _
  | poly _ _ ih => exact ih _

theorem idProject (x) : project (fun _ => True) id x = x := by
  funext z;simp [project]

theorem passed (h : Drive l t σ v b R) (a : (interp l t σ).holds x) :
    R.holds (project v b x) := by
  induction h generalizing x with
  | var => rw [idProject];exact a
  | arrow e _ ih =>
    rw [interp] at a
    rw [← push]
    exact ih (a _ e)
  | poly e _ ih =>
    rw [interp] at a
    rw [← push]
    exact ih (a _ _ e)

theorem failing (h : ¬ (interp l t σ).holds x) :
    ∃ v b R, Drive l t σ v b R ∧ ¬ R.holds (project v b x) := by
  induction t generalizing σ x with
  | var i => exact ⟨_,_,_,.var σ i,by rwa [idProject]⟩
  | arr s t _ ih =>
    rw [interp] at h
    obtain ⟨y,u⟩ := Classical.not_forall.mp h
    obtain ⟨k,a⟩ := Classical.not_imp.mp u
    obtain ⟨v,b,R,e,d⟩ := ih a
    exact ⟨_,_,_,.arrow k e,by rwa [← push]⟩
  | all t ih =>
    rw [interp] at h
    obtain ⟨L,u⟩ := Classical.not_forall.mp h
    obtain ⟨X,a⟩ := Classical.not_forall.mp u
    obtain ⟨k,p⟩ := Classical.not_imp.mp a
    obtain ⟨v,b,R,e,d⟩ := ih p
    exact ⟨_,_,_,.poly k e,by rwa [← push]⟩

theorem privateReturn (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow (chosen f)) t base v b R)
    (u : ¬ R.holds (project v b (output e (chosen f) all))) (i) :
    v (chosen f i) ∧ (b (chosen f i)).1 = i ∧
    ¬ project v b (output e (chosen f) (fun j => j ≠ i)) (b (chosen f i)) := by
  have p := passed h ((restricted a g (fun j => j ≠ i)).mpr ⟨i,fun k => k rfl⟩)
  have m : v (chosen f i) ∧ ¬ project v b (output e (chosen f) (fun j => j ≠ i))
      (b (chosen f i)) := by
    apply Classical.byContradiction
    intro k
    apply u
    apply R.smaller _ p
    rintro z ⟨x,w,o,rfl⟩
    rcases w with w|⟨j,_,rfl⟩
    · exact ⟨x,.inl w,o,rfl⟩
    by_cases e : j = i
    · subst j;exact Classical.byContradiction fun s => k ⟨o,s⟩
    exact ⟨_,.inr ⟨j,e,rfl⟩,o,rfl⟩
  exact ⟨m.1,(sameName h _).trans (headAt g _),m.2⟩

end F17.TraceSubsets
