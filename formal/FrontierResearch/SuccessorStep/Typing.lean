import FrontierResearch.SuccessorStep.Values

/-! Downward closed tests on sets of term tokens.
Every test can be used with the empty type label set. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

structure Test where
  holds : SetD → Prop
  empty : holds (nothing _)
  smaller : ∀ {x y}, sub x y → holds y → holds x

abbrev Assign := Nat → Test
structure Policy where
  permits : SetL → Test → Prop
  all : ∀ X, permits (nothing _) X

theorem fewer {w : Slot A B} {p q x} (h : sub p q) :
    sub (run w p x) (run w q x) := by
  rintro z ⟨k,c,a⟩;exact ⟨k,h _ c,a⟩

theorem noResult (w : Slot A B) x : run w (nothing _) x = nothing _ := by
  funext z;simp [run,nothing]

noncomputable def arr (U V : Test) : Test where
  holds f := ∀ x, U.holds x → V.holds (call f x)
  empty := by intro x _;rw [call,noResult];exact V.empty
  smaller h c x a := V.smaller (fewer h) (c x a)

noncomputable def allT (m : Policy) (B : Test → Test) : Test where
  holds f := ∀ L X, m.permits L X → (B X).holds (atType f L)
  empty := by intro L X _;rw [atType,noResult];exact (B X).empty
  smaller h c L X a := (B X).smaller (fewer h) (c L X a)

noncomputable def interp (m : Policy) : Ty → Assign → Test
  | .var i, σ => σ i
  | .arr a b, σ => arr (interp m a σ) (interp m b σ)
  | .all b, σ => allT m (fun X => interp m b (front X σ))

theorem weak (m : Policy) (t k P σ) :
    interp m (Ty.liftAt k t) (add k P σ) = interp m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,interp,f,g]
  | all b h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (m : Policy) (t k u σ) :
    interp m (Ty.put k u t) σ = interp m t (add k (interp m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr a b f g => simp only [Ty.put,interp,f,g]
  | all b h => simp only [Ty.put,interp,h,front,weak,← next]


variable {m : Policy}

def allowed (m : Policy) (σ : Assign) (ξ : E Nat) := ∀ i, m.permits (ξ i) (σ i)
def good (m : Policy) (σ : Assign) (Γ : List Ty) (ρ : E Node) :=
  ∀ i t, Γ[i]? = some t → (interp m t σ).holds (ρ i)

theorem allowedAt {σ ξ} (k : allowed m σ ξ) (a) :
    m.permits (tag a ξ) (interp m a σ) := by
  cases a with
  | var i => exact k i
  | _ => exact m.all _

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ ρ}
    (k : allowed m σ ξ) (v : good m σ Γ ρ) :
    (interp m a σ).holds (read ξ ρ t) := by
  induction h generalizing σ ξ ρ with
  | var h => rw [readVar];exact v _ _ h
  | app _ _ f x =>
    rw [readApp]
    have y := f k v
    rw [interp] at y
    exact y _ (x k v)
  | @inst _ _ _ t b _ _ ih =>
    rw [readInst,substTy]
    have g := ih k v
    rw [interp] at g
    exact g _ _ (allowedAt k t)
  | @lam _ Γ a b t _ _ ih =>
    rw [interp]
    intro x e;rw [readLam]
    apply ih k
    rintro (_|i) j l
    · simp at l; subst j;exact e
    exact v i j l
  | @gen _ Γ t b _ ih =>
    rw [interp]
    intro L X c;rw [readGen]
    apply ih
    · rintro (_|i)
      · exact c
      exact k i
    intro i j e
    rw [List.getElem?_map] at e
    obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [front,weak]
    exact v i a l

def least : Test where
  holds x := ∀ z, ¬ x z
  empty _ := id
  smaller s h z e := h z (s z e)

def base : Assign := fun _ => least
noncomputable def J (m : Policy) (t : Ty) := interp m t base

theorem program {u} (h : Has 0 [] u (.arr s t)) (m : Policy) :
    (arr (J m s) (J m t)).holds (closed u) := by
  have a := typed h (σ:=base) (ξ:=void _) (ρ:=void _) (m:=m)
    (fun _ => m.all _) (by simp [good])
  rwa [interp] at a

noncomputable def payload (m : Policy) (X : Test) := allT m (fun Z => arr Z X)
noncomputable def handler (m : Policy) (U A : Test) :=
  allT m (fun X => arr (arr X U) (arr (arr X A) (arr (payload m X) A)))
noncomputable def layer (m : Policy) (U : Test) :=
  allT m (fun A => arr (handler m U A) A)

theorem unfoldT (m : Policy) (t σ) :
    interp m (T t) σ = layer m (interp m t σ) := by
  unfold T RAlg P a
  simp only [interp,front,weak]
  rfl

theorem layerJ (m : Policy) (t) : J m (T t) = layer m (J m t) := unfoldT m t _

end F17.SuccessorStep
