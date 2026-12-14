import FrontierResearch.SuccessorStep.Step

/-! A failed implication at an arrow may be followed into
the domain using only tokens actually demanded by the function. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

def loses (P Q : Test) (x) := P.holds x ∧ ¬ Q.holds x
def diff (p : Bool) (P Q : Test) (x) :=
  if p then loses P Q x else loses Q P x

noncomputable def needs (f : SetD) : SetD :=
  fun z => ∃ u, f u ∧ member z (forest.tm.arg u)

noncomputable def trim (f x : SetD) : SetD := fun z => x z ∧ needs f z

theorem trimmed (f x) : call f (trim f x) = call f x := by
  funext z;apply propext
  simp only [call,run,fitsMembers,trim]
  constructor
  · rintro ⟨k,h,e⟩;exact ⟨k,h,fun p i => (e p i).1⟩
  rintro ⟨k,h,e⟩
  exact ⟨k,h,fun p i => ⟨e p i,_,h,by rwa [forest.tm.left]⟩⟩

variable {U V U' V' : Test} {f x v : SetD} {m l : Policy}
  {R S : Test → Test} {p : Bool} {σ τ : Assign}

theorem atArrow (h : loses (arr U V) (arr U' V') f) :
    ∃ x, sub x (needs f) ∧ (loses U' U x ∨ loses V V' (call f x)) := by
  have a : ¬ ∀ x, U'.holds x → V'.holds (call f x) := h.2
  obtain ⟨x,b⟩ := Classical.not_forall.mp a
  obtain ⟨e,r⟩ := Classical.not_imp.mp b
  refine ⟨trim f x,fun _ q => q.2,?_⟩
  by_cases c : U.holds (trim f x)
  · right;exact ⟨h.1 _ c,by rwa [trimmed]⟩
  exact .inl ⟨U'.smaller (fun _ q => q.1) e,c⟩

theorem arrowDiff (h : diff p (arr U V) (arr U' V') f) :
    ∃ x, sub x (needs f) ∧ (diff (!p) U U' x ∨ diff p V V' (call f x)) := by
  cases p <;> exact atArrow h

theorem atAll (h : loses (allT m R) (allT l S) f) :
    ∃ L X, l.permits L X ∧ ¬ (S X).holds (atType f L) := by
  have a : ¬ ∀ L X, l.permits L X → (S X).holds (atType f L) := h.2
  obtain ⟨L,b⟩ := Classical.not_forall.mp a
  obtain ⟨X,c⟩ := Classical.not_forall.mp b
  exact ⟨L,X,Classical.not_imp.mp c⟩

theorem sameAll (h : diff p (allT m R) (allT m S) f) :
    ∃ L X, m.permits L X ∧ diff p (R X) (S X) (atType f L) := by
  cases p
  · change loses _ _ _ at h
    obtain ⟨L,X,e,b⟩ := atAll h
    exact ⟨L,X,e,h.1 _ _ e,b⟩
  change loses _ _ _ at h
  obtain ⟨L,X,e,b⟩ := atAll h
  exact ⟨L,X,e,h.1 _ _ e,b⟩

inductive Observe (y : SetD) : Nat → Bool → Ty → SetD → Prop where
  | here (k) : Observe y k true (.var k) y
  | left {k p s t f x} : sub x (needs f) → Observe y k (!p) s x → Observe y k p (.arr s t) f
  | right {k p s t f x} : sub x (needs f) → Observe y k p t (call f x) →
      Observe y k p (.arr s t) f
  | poly {k p t f L} : Observe y (k+1) p t (atType f L) → Observe y k p (.all t) f

def extendsAt (σ τ : Assign) (k : Nat) :=
  (∀ i, i ≠ k → σ i = τ i) ∧ (∀ x, (τ k).holds x → (σ k).holds x)

theorem observe {k} (e : extendsAt σ τ k) (h : diff p (interp m t σ) (interp m t τ) f) :
    ∃ y, Observe y k p t f ∧ loses (σ k) (τ k) y := by
  induction t generalizing σ τ k p f with
  | var i =>
    rw [interp,interp] at h
    by_cases g : i = k
    · subst i;cases p
      · exact False.elim (h.2 (e.2 f h.1))
      exact ⟨f,.here k,h⟩
    rw [e.1 _ g] at h
    cases p <;> exact False.elim (h.2 h.1)
  | arr a b ih jh =>
    rw [interp,interp] at h
    obtain ⟨x,d,w|w⟩ := arrowDiff h
    · obtain ⟨y,u,r⟩ := ih e w
      exact ⟨y,.left d u,r⟩
    obtain ⟨y,u,r⟩ := jh e w
    exact ⟨y,.right d u,r⟩
  | all b ih =>
    rw [interp,interp] at h
    obtain ⟨L,X,_,d⟩ := sameAll h
    have g : extendsAt (front X σ) (front X τ) (k+1) := by
      refine ⟨?_,e.2⟩
      rintro (_|i) a
      · rfl
      exact e.1 _ (by omega)
    obtain ⟨y,u,r⟩ := ih g d
    exact ⟨y,.poly u,r⟩

end F17.SuccessorStep
