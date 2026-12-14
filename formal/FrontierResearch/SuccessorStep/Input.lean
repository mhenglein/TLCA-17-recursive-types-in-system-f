import FrontierResearch.SuccessorStep.Typing

/-! The same untyped input and its actual encoding in both tests. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

def one {A : Type} (x : A) : Pred A := fun z => z = x
def trial (i : Nat) := one (leaf i)
def M := one 1

def baseline : Policy where
  permits L _ := L = nothing _ ∨ L = M
  all _ := .inl rfl

def filtered (v : SetD) : Policy where
  permits L X := L = nothing _ ∨ (L = M ∧ (X.holds v ∨ ∃ i, X.holds (trial i)))
  all _ := .inl rfl

theorem mark {v L X} (q : (filtered v).permits L X) (h : L 1) :
    X.holds v ∨ ∃ i, X.holds (trial i) := by
  rcases q with rfl|⟨_,q⟩
  · exact False.elim h
  exact q

theorem bottomTerm (i) : forest.tm.code 0 (leaf i) = leaf i := by
  have h := forest.tm.eta (leaf i)
  have l : forest.tm.arg (leaf i) = 0 := (TraceRelabeling.bottom TraceRelabeling.tm).1
  have r : forest.tm.result (leaf i) = leaf i :=
    Prod.ext rfl (Prod.ext rfl (TraceRelabeling.bottom TraceRelabeling.tm).2)
  rwa [l,r] at h

theorem bottomType (i) : forest.ty.code 0 (leaf i) = leaf i := by
  have h := forest.ty.eta (leaf i)
  have l : forest.ty.arg (leaf i) = 0 := (TraceRelabeling.bottom TraceRelabeling.ty).1
  have r : forest.ty.result (leaf i) = leaf i :=
    Prod.ext rfl (Prod.ext (TraceRelabeling.bottom TraceRelabeling.ty).2 rfl)
  rwa [l,r] at h

theorem noLeaf (m : Policy) (t) {x} (h : (J m t).holds x) (i) : ¬ x (leaf i) := by
  induction t generalizing x with
  | var k => exact h _
  | arr a b _ ih =>
    intro e
    unfold J at h; rw [interp] at h
    exact ih (h _ (J m a).empty) ⟨0,by rwa [bottomTerm],fitsEmpty _⟩
  | all b ih =>
    intro e
    unfold J at h;rw [interp] at h
    have q := h _ _ (m.all least)
    have l : front least base = base := by funext i;cases i <;> rfl
    simp only [l] at q
    exact ih q ⟨0,by rwa [bottomType],fitsEmpty _⟩

-- The free type slot has label set M. The free term slots
-- contain d and the empty value used for the payload.
def stepCall : Tm := .app (.app (.app (.inst (.var 0) (.var 1))
  (.lam a (.var 0))) (.lam a (.app (.inst (.app (.var 2) (.var 0)) a) (.var 1)))) (.var 2)
noncomputable def input (d : SetD) : SetD :=
  read (front M (void _)) (front d (void _)) (.gen (.lam a stepCall))
noncomputable def ident : SetD := closed (.lam a (.var 0))
noncomputable def back (d : SetD) (L : SetL) (g : SetD) : SetD :=
  read (front L (front M (void _))) (front g (front d (void _)))
    (.lam a (.app (.inst (.app (.var 2) (.var 0)) a) (.var 1)))

theorem idAt (x) : call ident x = x := by
  rw [ident,closed,readLam,readVar]; rfl

theorem backAt (d L g x) : call (back d L g) x = call (atType (call d x) L) g := by
  simp only [back,readLam,readApp,readInst,readVar];rfl

theorem inputAt (d L g) :
    call (atType (input d) L) g =
      call (call (call (atType g M) ident) (back d L g)) (nothing _) := by
  simp only [input,readGen,readLam,stepCall,readApp,readInst,readVar]
  rfl

noncomputable def encoded (e r : Tm) := call (closed e) (input (closed r))

theorem inputPass {m : Policy} {d U} (u : (arr U (layer m U)).holds d)
    (p : m.permits M U) : (layer m U).holds (input d) := by
  intro L Y c g h
  rw [inputAt]
  apply h _ _ p
  · intro x e; rwa [idAt]
  · intro x e;rw [backAt];exact u x e _ _ c g h
  · exact (payload m U).empty

theorem ordinary {e r} (h : Embeds 0 (T t) t e r) :
    (J baseline t).holds (encoded e r) := by
  have d := program h.decode baseline
  rw [layerJ] at d
  apply program h.code baseline
  rw [layerJ]
  exact inputPass d (.inr rfl)

end F17.SuccessorStep
