import FrontierResearch.SelectorReader.Visible

/-! A candidate can be chosen independently at each structural tag.
Allow only tags of actual closed types. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (Can Assignment extendAt next ap bot apBot cp closedAp)

abbrev Policy := Ty → Can → Prop

def holds (W : Policy) : Ty → Assignment → D → Prop
  | .var i, σ, f => (σ i).holds f
  | .arr a b, σ, f => ∀ x, Closed x → holds W a σ x → holds W b σ (ap f x)
  | .all b, σ, f => ∀ i : Ty, i.ok 0 → ∀ c, W i c → holds W b (extendAt 0 c σ) (ap f (code i))

theorem basic (W t σ) : holds W t σ bot := by
  induction t generalizing σ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [apBot]; exact hb _
  | all b hb => intro i _ c _; rw [apBot]; exact hb _

def interp (W : Policy) (t : Ty) (σ : Assignment) : Can := ⟨holds W t σ, basic W t σ⟩

theorem weaken (W t k c σ) :
    holds W (Ty.liftAt k t) (extendAt k c σ) = holds W t σ := by
  induction t generalizing k σ with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => funext f; simp only [Ty.liftAt,holds,ha,hb]
  | all b hb => funext f; simp only [Ty.liftAt,holds,← next,hb]

theorem substitute (W t k u σ) :
    holds W (Ty.put k u t) σ = holds W t (extendAt k (interp W u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,interp]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb => funext f; simp only [Ty.put,holds,ha,hb]
  | all b hb =>
    have w (q) : interp W (u.liftAt 0) (extendAt 0 q σ) = interp W u σ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _
    funext f; simp only [Ty.put,holds,hb,w,next]

theorem fixed {t : Ty} (h : t.ok 0) (W σ τ) : holds W t σ = holds W t τ := by
  suffices e : ∀ a d, Ty.ok d a → ∀ b c : Assignment, (∀ i, i < d → b i = c i) →
      holds W a b = holds W a c from e t 0 h σ τ (by intro i v; omega)
  intro a
  induction a with
  | var i => intro d o b c p; simp [holds,p i o]
  | arr a b u v => intro d o r s p; simp [holds,u d o.1 _ _ p,v d o.2 _ _ p]
  | all b p =>
    intro d o r s v
    have g (q) : holds W b (extendAt 0 q r) = holds W b (extendAt 0 q s) := by
      apply p _ o
      intro i m
      cases i with
      | zero => rfl
      | succ i => exact v i (Nat.lt_of_succ_lt_succ m)
    simp only [holds,g]

structure Sound (W : Policy) : Prop where
  good : ∀ ⦃i q⦄, W i q → Good q.holds
  active : ∃ i, Ty.ok 0 i ∧ ∃ q, W i q

def initial : Assignment := fun _ => small

theorem goodHolds {W} (w : Sound W) (t) {σ : Assignment} (m : ∀ i, Good (σ i).holds) :
    Good (holds W t σ) := by
  induction t generalizing σ with
  | var i => exact m i
  | arr a b l r =>
    constructor
    · intro f g h k x p y
      exact (r m).down (h.app ((l m).legal p y)) (k x p y)
    intro f c h t v
    have z := (r m).cap (closedAp c tick) (h tick (cp _) ((l m).down tickSmall (basic _ _ _)))
    exact low (closedAp c _) z ⟨[challenge t],v,by
      intro a u; simp at u; subst a; exact tickSupplies _⟩
  | all b ih =>
    have j {i q} (u : W i q) : Good (holds W b (extendAt 0 q σ)) :=
      ih (fun n => by cases n; exact w.good u; exact m _)
    constructor
    · intro f g h k i o q u
      exact (j u).down (h.app (tagLegal i)) (k i o q u)
    intro f c h t v
    obtain ⟨i,o,q,u⟩ := w.active
    have z := (j u).cap (closedAp c (code i)) (h i o q u)
    exact low (closedAp c _) z ⟨[challenge t],v,by
      intro a y; simp at y; subst a; exact supply _ _⟩

theorem goodInitial {W} (w : Sound W) (t) : Good (holds W t initial) :=
  goodHolds w t (fun _ => smallGood)

end F17.SelectorReader
