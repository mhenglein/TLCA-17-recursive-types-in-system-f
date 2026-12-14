import FrontierResearch.SuccessorStep.Descent

/-! The first lost choice can be localized at one negative
universal with fixed outer parameters and a fixed argument. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

variable {p : Bool} {σ : Assign} {v f : SetD} {C : Test}

def enlarge (C : Test) (x : SetD) : Test where
  holds y := C.holds y ∨ sub y x
  empty := .inl C.empty
  smaller e h := h.elim (fun g => .inl (C.smaller e g))
    (fun g => .inr (fun z b => g _ (e z b)))

theorem extra (x) (g : loses (interp (filtered v) t (front (enlarge C x) σ))
    (interp (filtered v) t (front C σ)) f) :
    ∃ y, Observe y 0 true t f ∧ sub y x ∧ ¬ C.holds y := by
  have a : extendsAt (front (enlarge C x) σ) (front C σ) 0 := by
    refine ⟨?_,fun _ h => .inl h⟩
    rintro (_|i) e
    · contradiction
    rfl
  obtain ⟨y,u,h,k⟩ := observe (p:=true) a g
  exact ⟨y,u,Or.resolve_left h k,k⟩

def cut (v : SetD) (t : Ty) (f : SetD) (σ : Assign) (C : Test) :=
  (∀ X, (filtered v).permits M X → (interp (filtered v) t (front X σ)).holds f) ∧
  ¬ (interp (filtered v) t (front C σ)).holds f

theorem joinCut (g : cut v t f σ C) (x : SetD) (a : x = v ∨ ∃ i, x = trial i) :
    ∃ y, Observe y 0 true t f ∧ sub y x ∧ ¬ C.holds y := by
  apply extra (σ:=σ) (v:=v)
  refine ⟨g.1 _ (.inr ⟨rfl,?_⟩),g.2⟩
  rcases a with rfl|⟨i,rfl⟩
  · exact .inl (.inr fun _ e => e)
  exact .inr ⟨i,.inr fun _ e => e⟩

theorem allTrials (g : cut v t f σ C) (i : Nat) : Observe (trial i) 0 true t f := by
  obtain ⟨y,u,d,b⟩ := joinCut g _ (.inr ⟨i,rfl⟩)
  have a : y (leaf i) := by
    apply Classical.byContradiction;intro n
    apply b
    apply C.smaller _ C.empty
    intro z h
    have e : z = leaf i := d z h
    exact n (e ▸ h)
  have e : y = trial i := by
    funext z;apply propext
    exact ⟨d z,fun w => (show z = leaf i from w).symm ▸ a⟩
  rwa [← e]

structure Event (v : SetD) (t : Ty) (f : SetD) (σ : Assign) (C : Test) : Prop where
  lost : cut v t f σ C
  trials : ∀ i, Observe (trial i) 0 true t f
  part : ∃ y, Observe y 0 true t f ∧ sub y v ∧ ¬ C.holds y

inductive Reach (v : SetD) : Bool → Ty → SetD → Prop where
  | stop {t f σ C : _} : Event v t (atType f M) σ C → Reach v false (.all t) f
  | left {p s t f x : _} : sub x (needs f) → Reach v (!p) s x → Reach v p (.arr s t) f
  | right {p s t f x : _} : sub x (needs f) → Reach v p t (call f x) → Reach v p (.arr s t) f
  | poly {p t f L : _} : Reach v p t (atType f L) → Reach v p (.all t) f

theorem locate (h : diff p (interp baseline t σ) (interp (filtered v) t σ) f) :
    Reach v p t f := by
  induction t generalizing p f σ with
  | var i =>
    rw [interp,interp] at h
    cases p <;> exact False.elim (h.2 h.1)
  | arr a b ih jh =>
    rw [interp,interp] at h
    obtain ⟨x,d,w|w⟩ := arrowDiff h
    · exact .left d (ih w)
    exact .right d (jh w)
  | all b ih =>
    rw [interp,interp] at h
    cases p
    · change loses _ _ _ at h
      obtain ⟨L,X,e,u⟩ := atAll h
      by_cases g : (interp (filtered v) b (front X σ)).holds (atType f L)
      · exact .poly (ih (σ:=front X σ) ⟨g,u⟩)
      rcases e with rfl|rfl
      · exact False.elim (g (h.1 _ _ ((filtered v).all _)))
      have c : cut v b (atType f M) σ X := ⟨h.1 M,g⟩
      exact .stop ⟨c,allTrials c,joinCut c _ (.inl rfl)⟩
    change loses _ _ _ at h
    obtain ⟨L,X,e,u⟩ := atAll h
    have z : baseline.permits L X := e.imp_right And.left
    exact .poly (ih (σ:=front X σ) ⟨h.1 _ _ z,u⟩)

theorem required {e r} (a : Embeds 0 (T t) t e r) :
    Reach (encoded e r) true t (encoded e r) :=
  locate (σ:=base) ⟨ordinary a,fails a⟩

end F17.SuccessorStep
