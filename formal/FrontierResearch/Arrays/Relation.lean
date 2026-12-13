import FrontierResearch.Arrays.Budget

/-! Test all copies together. The supplied type may vary by
copy but not between coordinates of a single copy. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code)
open Tags (bot ap apBot)

abbrev Slot := Nat × Rows.Slot
abbrev Letters := Nat → Ty
def fixed (t : Ty) : Letters := fun _ => t
def validTag (t : Letters) := ∀ m, (t m).ok 0
abbrev Row := Slot → D
def diag (x : D) : Row := fun _ => x
def markTag (a : Letters) : Row := fun j => code (a j.1)
def good (x : Row) := ∀ j, Closed (x j)
def act (f x : Row) : Row := fun j => ap (f j) (x j)
theorem actBot (x) : act (diag bot) x = diag bot := funext fun _ => apBot _

structure Can where
  holds : Stage → Row → Prop
  base : ∀ n, holds n (diag bot)
  later : ∀ {n m : Stage} {x}, n ≤ m → holds n x → holds m x

abbrev Assignment := Nat → Can

def extendAt (k : Nat) (c : Can) (σ : Assignment) : Assignment := fun i =>
  if i < k then σ i else if i = k then c else σ (i-1)

theorem next (k c q σ) : extendAt (k+1) c (extendAt 0 q σ) = extendAt 0 q (extendAt k c σ) := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    simp [extendAt]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => simp

abbrev Policy := Letters → Can → Prop

def holds (W : Policy) : Ty → Assignment → Stage → Row → Prop
  | .var i, σ, n, f => (σ i).holds n f
  | .arr a b, σ, n, f => ∀ m, n ≤ m → ∀ x, good x → holds W a σ m x → holds W b σ m (act f x)
  | .all b, σ, n, f => ∀ m, n ≤ m → ∀ i : Letters, validTag i → ∀ c, W i c →
      holds W b (extendAt 0 c σ) m (act f (markTag i))

theorem basic (W t σ n) : holds W t σ n (diag bot) := by
  induction t generalizing σ n with
  | var i => exact (σ i).base _
  | arr a b _ hb => intro m _ x _ _; rw [actBot]; exact hb _ _
  | all b hb => intro m _ i _ c _; rw [actBot]; exact hb _ _

theorem later {W t σ n m x} (e : n ≤ m) (h : holds W t σ n x) : holds W t σ m x := by
  cases t with
  | var i => exact (σ i).later e h
  | _ => exact fun j a => h j (move e a)

def interp (W : Policy) (t : Ty) (σ : Assignment) : Can :=
  ⟨holds W t σ, basic W t σ, later⟩

theorem weaken (W t k c σ) :
    holds W (Ty.liftAt k t) (extendAt k c σ) = holds W t σ := by
  induction t generalizing k σ with
  | var i =>
    funext n f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => funext n f; simp only [Ty.liftAt,holds,ha,hb]
  | all b hb => funext n f; simp only [Ty.liftAt,holds,← next,hb]

theorem substitute (W t k u σ) :
    holds W (Ty.put k u t) σ = holds W t (extendAt k (interp W u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    funext n f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,interp]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb => funext n f; simp only [Ty.put,holds,ha,hb]
  | all b hb =>
    have w (q) : interp W (u.liftAt 0) (extendAt 0 q σ) = interp W u σ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _
    funext n f; simp only [Ty.put,holds,hb,w,next]

def matchesEnv (W σ n) (Γ : List Ty) (ρ : Slot → Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → holds W a σ n (fun j => ρ j i)


end F17.Arrays
