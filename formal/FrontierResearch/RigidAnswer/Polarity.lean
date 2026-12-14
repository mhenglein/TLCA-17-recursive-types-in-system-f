import FrontierResearch.RigidAnswer.Components
import FrontierResearch.ArbitraryCarrier.Cut

/-! A policy on all structural tags. The distinguished fresh tag b
stands for one opaque atom. All larger and smaller predicates are
computed simultaneously, including at the carrier tag. -/
namespace F17.RigidAnswer.Polarity
open Pure.Model Diagonal
open Tags (Can Assignment ap bot initial extendAt tiny)

def shape (b : Ty) (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a t => shape b (!p) a ∧ shape b p t
  | .all a => Ty.all a = b ∨ p = true ∧ shape b p a

def read (b : Ty) (W : Policy) : Ty → Assignment → D → Prop
  | .var i, σ, x => (σ i).holds x
  | .arr a t, σ, x => ∀ y, Closed y → read b W a σ y → read b W t σ (ap x y)
  | .all a, σ, x => if Ty.all a = b then tiny.holds x else
      ∀ i, Ty.ok 0 i → ∀ q, W i q → read b W a (extendAt 0 q σ) (ap x (code i))

def below (V W : Policy) := ∀ i q, V i q → W i q

theorem change {V W} (l : below V W) (b t σ x) :
    (shape b true t → read b W t σ x → read b V t σ x) ∧
    (shape b false t → read b V t σ x → read b W t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a t f g =>
    exact ⟨fun h u y cy v => (g _ _).1 h.2 (u y cy ((f _ _).2 h.1 v)),
      fun h u y cy v => (g _ _).2 h.2 (u y cy ((f _ _).1 h.1 v))⟩
  | all a ih =>
    by_cases e : Ty.all a = b
    · simp [read,e]
    rw [shape,shape,read,read,if_neg e,if_neg e]
    exact ⟨fun h u i o q y => (ih _ _).1 (h.resolve_left e).2 (u i o q (l i q y)),
      fun h => by have := (h.resolve_left e).1; contradiction⟩

/-- The bound is a lower bound at positive types and an upper bound
at negative ones. The two requirements agree at simple types. -/
def update (b : Ty) (W : Policy) : Policy := fun i q =>
  (shape b true i → ∀ x, read b W i initial x → q.holds x) ∧
  (shape b false i → ∀ x, q.holds x → read b W i initial x)

theorem mono {V W} (l : below V W) (b) : below (update b V) (update b W) :=
  fun i _ v => ⟨fun s x y => v.1 s _ ((change l b i initial x).1 s y),
    fun s x y => (change l b i initial x).2 s (v.2 s x y)⟩

def menu (b : Ty) : Policy := fun i q => ∀ W, below (update b W) W → W i q

theorem step (b) : below (update b (menu b)) (menu b) :=
  fun i q h W l => l i q (mono (V := menu b) (fun _ _ y => y W l) b i q h)

theorem unfoldMenu (b i q) : menu b i q ↔ update b (menu b) i q :=
  ⟨fun y => y _ (mono (step b) b),step b i q⟩

theorem fixed {t : Ty} {k} (o : t.ok k) (b W σ ρ) (e : ∀ i, i < k → σ i = ρ i) :
    read b W t σ = read b W t ρ := by
  induction t generalizing k σ ρ with
  | var i => simp [read,e i o]
  | arr a t u v => funext x; simp only [read,u o.1 σ ρ e,v o.2 σ ρ e]
  | all t ih =>
    have h (q) : read b W t (extendAt 0 q σ) = read b W t (extendAt 0 q ρ) := by
      apply ih o
      intro i w
      cases i with
      | zero => rfl
      | succ j => exact e j (Nat.lt_of_succ_lt_succ w)
    funext x; simp only [read,h]

def blank := Ty.all (.arr I (.var 0))
theorem blankOk : blank.ok 0 := by simp [blank,I,Ty.ok]

theorem choices {b : Ty} (ne : blank ≠ b) (ni : I ≠ b) (q) : menu b blank q := by
  apply step
  have y : ¬ shape b true blank ∧ ¬ shape b false blank := by
    unfold blank I at *
    simp [shape,ne,ni]
  exact ⟨fun h => False.elim (y.1 h),fun h => False.elim (y.2 h)⟩

end F17.RigidAnswer.Polarity
