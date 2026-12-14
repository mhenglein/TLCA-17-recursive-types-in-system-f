import FrontierResearch.TraceSubsets.Exact

/-! Reach one binder carrying all three observations, under
one assignment, by one path through the thinned encoding. -/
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

structure Event (q : SeqD) (t : Ty) (x : SetD) (σ : Assign) (C : Test) : Prop where
  cut : lost q t x σ C
  uniqueChoice : ∀ y, C.holds y ↔ proper q y
  full : Observe (family q) 0 true t x
  outside : ∀ z, ¬ family q z → Observe (one z) 0 true t x
  negative : ∀ i, Observe (remove q i) 0 false t x

inductive Reach (q : SeqD) : Bool → Ty → SetD → Prop where
  | stop {t x σ C : _} : Event q t (atType x M) σ C → Reach q false (.all t) x
  | left {p s t u x : _} : sub x (needs u) → Reach q (!p) s x → Reach q p (.arr s t) u
  | right {p s t u x : _} : sub x (needs u) → Reach q p t (call u x) → Reach q p (.arr s t) u
  | poly {p t u L : _} : Reach q p t (atType u L) → Reach q p (.all t) u

theorem locate {p σ x} (h : diff p (interp wide t σ) (interp (narrow q) t σ) x) :
    Reach q p t x := by
  induction t generalizing p x σ with
  | var i =>
    rw [interp,interp] at h
    cases p <;> exact False.elim (h.2 h.1)
  | arr a b ih jh =>
    rw [interp,interp] at h
    obtain ⟨z,d,w|w⟩ := arrowDiff h
    · exact .left d (ih w)
    exact .right d (jh w)
  | all b ih =>
    rw [interp,interp] at h
    cases p
    · change loses _ _ _ at h
      obtain ⟨L,X,e,u⟩ := atAll h
      by_cases g : (interp (narrow q) b (front X σ)).holds (atType x L)
      · exact .poly (ih (σ:=front X σ) ⟨g,u⟩)
      rcases e with k|⟨rfl,_⟩
      · exact False.elim (g (h.1 _ _ (.inl k)))
      have c : lost q b (atType x M) σ X := ⟨fun P v => h.1 M P (.inr ⟨rfl,v⟩),g⟩
      exact .stop ⟨c,unique (excluded c),exactly c,fun _ => outsider c,deletions c⟩
    change loses _ _ _ at h
    obtain ⟨L,X,e,u⟩ := atAll h
    have z : wide.permits L X := e.imp_right (fun w => ⟨w.1,trivial⟩)
    exact .poly (ih (σ:=front X σ) ⟨h.1 _ _ z,u⟩)

theorem required (b : Embeds 0 (T t) t e d) (g : Select e d f) :
    Reach (chosen f) true t (output e (chosen f) all) :=
  locate (σ:=base) ⟨unrestricted b g _,allFail b g⟩

end F17.TraceSubsets
