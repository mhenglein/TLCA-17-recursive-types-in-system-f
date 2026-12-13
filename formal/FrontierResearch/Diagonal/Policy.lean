import FrontierResearch.Diagonal.Sound

/-! A candidate can be chosen independently at each structural tag.
Allow only tags of actual closed types. -/
namespace F17.Diagonal
open Pure.Model
open Tags (Can Assignment extendAt next ap bot apBot cp)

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

def full : Policy := fun _ _ => True

def guard (n : Ty) (w : D) : Policy := fun a q =>
  a = n → q.holds w ∨ q.holds Fibre.hi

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

def vv := Ty.all (.var 0)
theorem validVV : vv.ok 0 := Nat.zero_lt_succ 0

def other (n : Ty) := if n = vv then I else vv

theorem differs (n) : (other n).ok 0 ∧ other n ≠ n := by
  unfold other
  split
  · subst n; exact ⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,by decide⟩
  · exact ⟨validVV,Ne.symm (by assumption)⟩

theorem rejects {W : Policy} {v : Ty} (o : v.ok 0) (u : W v Tags.tiny)
    (t : Ty) : ¬ holds W t Tags.initial Fibre.hi := by
  induction t with
  | var i => exact fun h => show Tags.bot .ground from (h : Fibre.hi = bot) ▸
      (show Fibre.hi .ground from Ent.refl)
  | arr a b _ p =>
    intro h
    have k := h bot Tags.cb (basic _ _ _)
    rw [Fibre.hiAp Tags.cb] at k
    exact p k
  | all b p =>
    intro h
    have k := h v o _ u
    rw [Tags.same,Fibre.hiAp (x := code v) (cp _)] at k
    exact p k

end F17.Diagonal
