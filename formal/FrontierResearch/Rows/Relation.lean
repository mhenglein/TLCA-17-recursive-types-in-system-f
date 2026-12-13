import FrontierResearch.Finite.Exclusion

/-! The logical relation of Lattice/Relation with a principal
coordinate and a separate coordinate for each answer. A quantified
argument has the same type tag in all coordinates. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code)
open Tags (bot ap apBot)

abbrev Slot := Option Ty
abbrev Row := Slot → D
def diag (x : D) : Row := fun _ => x
def good (x : Row) := ∀ j, Closed (x j)
def act (f x : Row) : Row := fun j => ap (f j) (x j)
theorem actBot (x) : act (diag bot) x = diag bot := funext fun _ => apBot _

structure Can where
  holds : Row → Prop
  base : holds (diag bot)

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

abbrev Policy := Ty → Can → Prop

def holds (W : Policy) : Ty → Assignment → Row → Prop
  | .var i, σ, f => (σ i).holds f
  | .arr a b, σ, f => ∀ x, good x → holds W a σ x → holds W b σ (act f x)
  | .all b, σ, f => ∀ i : Ty, i.ok 0 → ∀ c, W i c → holds W b (extendAt 0 c σ) (act f (diag (code i)))

theorem basic (W t σ) : holds W t σ (diag bot) := by
  induction t generalizing σ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [actBot]; exact hb _
  | all b hb => intro i _ c _; rw [actBot]; exact hb _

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

def matchesEnv (W σ) (Γ : List Ty) (ρ : Slot → Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → holds W a σ (fun j => ρ j i)


end F17.Rows
