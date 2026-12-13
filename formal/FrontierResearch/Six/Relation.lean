import FrontierResearch.Fibre.Window

/-! Six coordinates. The extra two positions let the four-place calculation
run independently of the single varying coordinate in the witness. -/

namespace F17.Six
open Pure.Model Tags

inductive Slot where
  | a | b | c | d | e | f
  deriving DecidableEq

abbrev Row := Slot → D
def row (w x y z p q : D) : Row
  | .a => w
  | .b => x
  | .c => y
  | .d => z
  | .e => p
  | .f => q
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

abbrev Policy := Nat → Can → Prop

def holds (W : Policy) : Ty → Assignment → Row → Prop
  | .var i, σ, f => (σ i).holds f
  | .arr a b, σ, f => ∀ x, good x → holds W a σ x → holds W b σ (act f x)
  | .all b, σ, f => ∀ i c, W i c → holds W b (extendAt 0 c σ) (act f (diag (codes.get i)))

theorem basic (W t σ) : holds W t σ (diag bot) := by
  induction t generalizing σ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [actBot]; exact hb _
  | all b hb => intro i c _; rw [actBot]; exact hb _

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

def compatible (W : Policy) (ξ : Env) (σ : Assignment) :=
  ∀ j, ∃ i, W i (σ j) ∧ ξ j = codes.get i

theorem allowed {W : Policy} (w : ∀ c, W 0 c) {ξ σ} (l : compatible W ξ σ) (a) :
    ∃ i, W i (interp W a σ) ∧ tag a ξ = codes.get i := by
  cases a with
  | var j =>
    have e : interp W (.var j) σ = σ j := by
      unfold interp; cases h : σ j
      simp only [holds,h]
    rw [e]; exact l j
  | _ => exact ⟨0,w _,rfl⟩

theorem typing {n Γ m t} (h : Has n Γ m t) {W : Policy}
    (w : ∀ c, W 0 c) {ξ ρ σ} (g : Valid ξ) (r : ∀ j, Valid (ρ j))
    (l : compatible W ξ σ) (p : matchesEnv W σ Γ ρ) :
    holds W t σ (fun j => val m ξ (ρ j)) := by
  induction h generalizing ξ ρ σ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact hf g r l p _ (fun j => closedVal _ g (r j)) (ih g r l p)
  | @lam n Γ t u b _ _ hb =>
    intro X hx q
    have e : act (fun j => val (.lam t b) ξ (ρ j)) X =
        fun j => val b ξ (push (X j) (ρ j)) := by
      funext j; exact eval (finVal _ (fixed ξ) (change (ρ j))) (hx j)
    rw [e]
    apply hb g (fun j => (r j).pushD (hx j)) l
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; exact q
    | succ j => exact p j a hi
  | @inst n Γ f a b hf _ ih =>
    obtain ⟨i,hi,eq⟩ := allowed w l a
    simp only [val,eq,substitute]
    exact ih g r l p i _ hi
  | @gen n Γ b t _ hb =>
    intro i c hi
    have e : act (fun j => val (.gen b) ξ (ρ j)) (diag (codes.get i)) =
        fun j => val b (push (codes.get i) ξ) (ρ j) := by
      funext j; exact eval (finVal _ (change ξ) (fixed (ρ j))) (codes.valid i)
    rw [e]
    apply hb (g.pushD (codes.valid i)) r
    · intro j
      cases j with
      | zero => exact ⟨i,hi,rfl⟩
      | succ j => exact l j
    · intro j a hj
      rw [List.getElem?_map] at hj
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [weaken]; exact p j b hb'

end F17.Six
