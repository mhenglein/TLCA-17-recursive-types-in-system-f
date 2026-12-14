import FrontierResearch.RigidAnswer.Components
import FrontierResearch.ArbitraryCarrier.Cut

/-! A policy on all structural tags. The distinguished fresh tag b
stands for one opaque atom. The lower bounds are computed simultaneously. Every menu includes
the total predicate, including at the carrier tag. -/
namespace F17.RigidAnswer.Polarity
open Pure.Model Diagonal
open Tags (Can Assignment ap bot extendAt)
open Instances (sign)

def total : Assignment := fun _ => topCan

def ignores (b : Ty) : Ty → Prop
  | .var _ => False
  | .arr _ t => ignores b t
  | .all a => Ty.all a = b ∨ ignores b a

def shape (b : Ty) (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a t => ignores b t ∨ shape b (!p) a ∧ shape b p t
  | .all a => ignores b (.all a) ∨ (p = true ∨ sign false 0 a) ∧ shape b p a

def read (b : Ty) (W : Policy) : Ty → Assignment → D → Prop
  | .var i, σ, x => (σ i).holds x
  | .arr a t, σ, x => ∀ y, Closed y → read b W a σ y → read b W t σ (ap x y)
  | .all a, σ, x => if Ty.all a = b then True else
      ∀ i, Ty.ok 0 i → ∀ q, W i q → read b W a (extendAt 0 q σ) (ap x (code i))

def below (V W : Policy) := ∀ i q, V i q → W i q

theorem ignored {b t} (h : ignores b t) (W σ x) : read b W t σ x := by
  induction t generalizing σ x with
  | var => exact False.elim h
  | arr a t _ ih => exact fun _ _ _ => ih h _ _
  | all t ih =>
    rw [read]
    split
    · trivial
    next e => exact fun _ _ _ _ => ih (h.resolve_left e) _ _

theorem skip {b t} (h : ignores b t) (p) : shape b p t := by
  cases t with
  | var => exact False.elim h
  | arr | all => exact .inl h

theorem upper {b t} (p : shape b false t) (W σ x)
    (h : ∀ j, sign false j t ∨ σ j = topCan) : read b W t σ x := by
  induction t generalizing σ x with
  | var i =>
    have z := (h i).resolve_left (by simp [sign])
    rw [read,z]; trivial
  | arr a t _ ih =>
    rcases p with u|z
    · exact ignored (t := .arr a t) u W σ x
    exact fun _ _ _ => ih z.2 _ _ (fun j => (h j).imp_left And.right)
  | all t ih =>
    rcases p with u|z
    · exact ignored u W σ x
    rw [read]
    split
    · trivial
    intro i _ q _
    apply ih z.2
    intro j
    cases j with
    | zero => exact .inl (z.1.resolve_left (by decide))
    | succ j => exact h j

theorem variance {b W} {c d : Can} (s : sub c d) (t : Ty) (σ j x) :
    (sign true j t → read b W t (extendAt j c σ) x → read b W t (extendAt j d σ) x) ∧
    (sign false j t → read b W t (extendAt j d σ) x → read b W t (extendAt j c σ) x) := by
  induction t generalizing σ j x with
  | var i =>
    by_cases e : i = j
    · subst i
      simp only [sign,read,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => s _,fun v => False.elim (by have := v trivial; contradiction)⟩
    simp [sign,read,extendAt,e]
  | arr a t f g =>
    exact ⟨fun p u y cy v => (g _ _ _).1 p.2 (u y cy ((f _ _ _).2 p.1 v)),
      fun p u y cy v => (g _ _ _).2 p.2 (u y cy ((f _ _ _).1 p.1 v))⟩
  | all a ih =>
    rw [read,read]
    split
    · simp
    constructor
    · intro p u i o q v
      rw [← Tags.next]
      exact (ih _ _ _).1 p (by rw [Tags.next]; exact u i o q v)
    · intro p u i o q v
      rw [← Tags.next]
      exact (ih _ _ _).2 p (by rw [Tags.next]; exact u i o q v)

theorem change {V W} (l : below V W) (full : ∀ i, V i topCan) (b t σ x) :
    (shape b true t → read b W t σ x → read b V t σ x) ∧
    (shape b false t → read b V t σ x → read b W t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a t f g =>
    constructor
    · rintro (u|h) y
      · exact ignored (t := .arr a t) u _ _ _
      exact fun z c v => (g _ _).1 h.2 (y z c ((f _ _).2 h.1 v))
    · rintro (u|h) y
      · exact ignored (t := .arr a t) u _ _ _
      exact fun z c v => (g _ _).2 h.2 (y z c ((f _ _).1 h.1 v))
  | all a ih =>
    by_cases d : ignores b (.all a)
    · exact ⟨fun _ _ => ignored d _ _ _,fun _ _ => ignored d _ _ _⟩
    have e : Ty.all a ≠ b := fun z => d (.inl z)
    rw [shape,shape,read,read,if_neg e,if_neg e]
    constructor
    · exact fun h u i o q y => (ih _ _).1 (h.resolve_left d).2 (u i o q (l i q y))
    intro h u i o q _
    have z := h.resolve_left d
    apply (variance (d := topCan) (c := q) (fun _ _ => trivial) a σ 0 _).2
      (z.1.resolve_left (by decide))
    exact (ih _ _).2 z.2 (u i o topCan (full i))

def enlarge (W : Policy) : Policy := fun i q => W i q ∨ q = topCan

def update (b : Ty) (W : Policy) : Policy := fun i q =>
  shape b true i → ∀ x, read b (enlarge W) i total x → q.holds x

theorem mono {V W} (l : below V W) (b) : below (update b V) (update b W) := by
  have e : below (enlarge V) (enlarge W) := fun i q p => p.imp_left (l i q)
  exact fun i _ v s x y => v s x ((change e (fun _ => .inr rfl) b i total x).1 s y)

def menu (b : Ty) : Policy := fun i q => ∀ W, below (update b W) W → W i q

theorem step (b) : below (update b (menu b)) (menu b) :=
  fun i q h W l => l i q (mono (V := menu b) (fun _ _ y => y W l) b i q h)

theorem allTop (b i) : menu b i topCan := step b i _ (fun _ _ _ => trivial)

theorem unfoldMenu (b i q) : menu b i q ↔
    (shape b true i → ∀ x, read b (menu b) i total x → q.holds x) := by
  have u : menu b i q ↔ update b (menu b) i q :=
    ⟨fun y => y _ (mono (step b) b),step b i q⟩
  have e : enlarge (menu b) = menu b := by
    funext j v
    exact propext ⟨by rintro (h|rfl); exact h; exact allTop _ _,Or.inl⟩
  rw [u,update,e]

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
  apply (unfoldMenu _ _ _).mpr
  have y : ¬ shape b true blank := by
    unfold blank I at *
    simp [shape,ne,ni,ignores,sign]
  exact fun h => False.elim (y h)

end F17.RigidAnswer.Polarity
