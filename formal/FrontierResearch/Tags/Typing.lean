import FrontierResearch.Tags.Conversion

namespace F17.Tags
open Pure.Model

structure Codes where
  get : Nat → D
  valid : ∀ i, Closed (get i)
  zero : get 0 = bot

structure Can where
  holds : D → Prop
  base : holds bot

abbrev Assignment := Nat → Can
abbrev World := Nat → Prop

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

def holds (z : Codes) (W : World) : Ty → Assignment → D → Prop
  | .var i, σ, f => (σ i).holds f
  | .arr a b, σ, f => ∀ x, Closed x → holds z W a σ x → holds z W b σ (ap f x)
  | .all b, σ, f => ∀ i, W i → ∀ c, holds z W b (extendAt 0 c σ) (ap f (z.get i))

@[simp] theorem apBot (x) : ap bot x = bot := by
  funext a; simp [ap,bot]

theorem basic (z W t σ) : holds z W t σ bot := by
  induction t generalizing σ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [apBot]; exact hb _
  | all b hb => intro i _ c; rw [apBot]; exact hb _

def interp (z : Codes) (W : World) (t : Ty) (σ : Assignment) : Can := ⟨holds z W t σ, basic z W t σ⟩

theorem weaken (z W t k c σ) :
    holds z W (Ty.liftAt k t) (extendAt k c σ) = holds z W t σ := by
  induction t generalizing k σ with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => funext f; simp only [Ty.liftAt,holds,ha,hb]
  | all b hb => funext f; simp only [Ty.liftAt,holds,← next,hb]

theorem substitute (z W t k u σ) :
    holds z W (Ty.put k u t) σ = holds z W t (extendAt k (interp z W u σ) σ) := by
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
    have w (q) : interp z W (u.liftAt 0) (extendAt 0 q σ) = interp z W u σ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _ _
    funext f; simp only [Ty.put,holds,hb,w,next]

def Allowed (z : Codes) (W : World) (ξ : Env) :=
  ∀ i, ∃ j, W j ∧ ξ i = z.get j

theorem allowedTag {z} {W : World} {ξ} (w : W 0) (h : Allowed z W ξ) (t) :
    ∃ i, W i ∧ tag t ξ = z.get i := by
  cases t with
  | var i => exact h i
  | _ => exact ⟨0,w,z.zero.symm⟩

def Matches (z W σ) (Γ : List Ty) (ρ : Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → holds z W a σ (ρ i)

/-- The predicate of a quantified instance may itself quantify over
    all candidates. The code is determined separately by syntax. -/
theorem fundamental {n Γ m t} (h : Has n Γ m t) {z : Codes} {W : World}
    (w : W 0) {ξ ρ σ} (g : Valid ξ) (r : Valid ρ)
    (l : Allowed z W ξ) (p : Matches z W σ Γ ρ) :
    holds z W t σ (val m ξ ρ) := by
  induction h generalizing ξ ρ σ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact hf g r l p _ (closedVal _ g r) (ih g r l p)
  | lam _ _ hb =>
    intro X hx q
    rw [val, eval (finVal _ (fixed ξ) (change ρ)) hx]
    apply hb g (r.pushD hx) l
    intro i a hi
    cases i with
    | zero =>
      simp at hi; subst a; exact q
    | succ j => exact p j a hi
  | @inst n Γ f a b hf _ ih =>
    obtain ⟨i,hi,eq⟩ := allowedTag w l a
    rw [val,eq,substitute]
    exact ih g r l p i hi _
  | gen _ hb =>
    intro i hi c
    rw [val,eval (finVal _ (change ξ) (fixed ρ)) (z.valid i)]
    apply hb (g.pushD (z.valid i)) r
    · intro j
      cases j with
      | zero => exact ⟨i,hi,rfl⟩
      | succ j => exact l j
    · intro j a hj
      rw [List.getElem?_map] at hj
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [weaken]; exact p j b hb'

end F17.Tags
