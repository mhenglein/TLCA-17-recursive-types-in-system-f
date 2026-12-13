import FrontierResearch.Tags.Boundary

namespace F17.Stages
open Pure.Model Tags

abbrev late := holds codes allTags

/-- The local part of the early test. At an arrow or quantifier,
    inputs and outputs must also pass the later test. -/
def localTest : Ty → Assignment → Assignment → D → Prop
  | .var i, σ, _, f => (σ i).holds f
  | .arr a b, σ, τ, f => ∀ x, Closed x →
      (late a τ x ∧ localTest a σ τ x) →
      (late b τ (ap f x) ∧ localTest b σ τ (ap f x))
  | .all b, σ, τ, f => ∀ c d,
      late b (extendAt 0 d τ) (ap f bot) ∧
      localTest b (extendAt 0 c σ) (extendAt 0 d τ) (ap f bot)

def early (a σ τ x) := late a τ x ∧ localTest a σ τ x

theorem base (a σ τ) : localTest a σ τ bot := by
  induction a generalizing σ τ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _; rw [apBot]; exact ⟨basic _ _ _ _, hb _ _⟩
  | all b hb => intro c d; rw [apBot]; exact ⟨basic _ _ _ _, hb _ _⟩

def first (a : Ty) (σ τ : Assignment) : Can := ⟨localTest a σ τ,base a σ τ⟩

theorem liftLocal (t k c d σ τ) :
    localTest (Ty.liftAt k t) (extendAt k c σ) (extendAt k d τ) = localTest t σ τ := by
  induction t generalizing k σ τ with
  | var i => exact weaken codes allTags (.var i) k c σ
  | arr a b ha hb => funext f; simp only [Ty.liftAt,localTest,late,weaken,ha,hb]
  | all b hb => funext f; simp only [Ty.liftAt,localTest,late,← Tags.next,weaken,hb]

theorem putLocal (t k u σ τ) :
    localTest (Ty.put k u t) σ τ =
      localTest t (extendAt k (first u σ τ) σ) (extendAt k (interp codes allTags u τ) τ) := by
  induction t generalizing k σ τ u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,localTest,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,localTest,extendAt,first]
      · simp [Ty.put,localTest,extendAt,h,e]
  | arr a b ha hb => funext f; simp only [Ty.put,localTest,late,substitute,ha,hb]
  | all b hb =>
    have w (c d) : first (u.liftAt 0) (extendAt 0 c σ) (extendAt 0 d τ) = first u σ τ := by
      unfold first; congr 1; exact liftLocal _ _ _ _ _ _
    have v (d) : interp codes allTags (u.liftAt 0) (extendAt 0 d τ) = interp codes allTags u τ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _ _
    funext f; simp only [Ty.put,localTest,late,substitute,hb,w,v,Tags.next]

def emptyTags : Env := fun _ => bot

theorem zeroTag (a) : tag a emptyTags = bot := by cases a <;> rfl

theorem pushZero : push bot emptyTags = emptyTags := by
  funext i; cases i <;> rfl

def Agrees (σ τ) (Γ : List Ty) (ρ : Env) :=
  ∀ (i : Nat) a, Γ[i]? = some a → early a σ τ (ρ i)

theorem later {n Γ m t σ τ ρ} (h : Has n Γ m t) (r : Valid ρ) (p : Agrees σ τ Γ ρ) :
    late t τ (val m emptyTags ρ) :=
  fundamental h trivial (fun _ => cb) r (fun _ => ⟨0,trivial,rfl⟩) (fun i a e => (p i a e).1)

theorem typing {n Γ m t} (h : Has n Γ m t) {σ τ ρ} (r : Valid ρ) (p : Agrees σ τ Γ ρ) :
    early t σ τ (val m emptyTags ρ) := by
  induction h generalizing σ τ ρ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact (hf r p).2 _ (closedVal _ (fun _ => cb) r) (ih r p)
  | lam ha h hb =>
    refine ⟨later (.lam ha h) r p,?_⟩
    intro X hx q
    rw [val,eval (finVal _ (fixed emptyTags) (change ρ)) hx]
    apply hb (r.pushD hx)
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; exact q
    | succ j => exact p j a hi
  | @inst n Γ f a b hf _ ih =>
    unfold early late
    rw [val,zeroTag,substitute,putLocal]
    exact (ih r p).2 _ _
  | gen h hb =>
    refine ⟨later (.gen h) r p,?_⟩
    intro c d
    rw [val,eval (finVal _ (change emptyTags) (fixed ρ)) cb,pushZero]
    apply hb r
    intro j a hj
    rw [List.getElem?_map] at hj
    obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp hj
    unfold early late
    rw [weaken,liftLocal]; exact p j b e

end F17.Stages
