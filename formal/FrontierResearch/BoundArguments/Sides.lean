import FrontierResearch.Probes.Bound

/-! A neutral head passes the weaker test. Its arguments must pass
the stronger test. They agree at the final type variable. -/
namespace F17.BoundArguments
open Pure.Model Diagonal
open Tags (Can Assignment extendAt next ap bot apBot)
open Instances (sign)

variable {U V : Policy}

def side (U V : Policy) : Bool → Ty → Assignment → D → Prop
  | _, .var j, σ, f => (σ j).holds f
  | z, .arr a b, σ, f => ∀ x, Closed x → side U V (!z) a σ x → side U V z b σ (ap f x)
  | z, .all b, σ, f => ∀ i, Ty.ok 0 i → ∀ q, (if z then U else V) i q →
      side U V z b (extendAt 0 q σ) (ap f (code i))

theorem empty (U V z t σ) : side U V z t σ bot := by
  induction t generalizing σ with
  | var => exact (σ _).base
  | arr _ _ _ r => intro x _ _; rw [apBot]; exact r _
  | all _ h => intro i _ q _; rw [apBot]; exact h _

def upper (U V : Policy) (t : Ty) (σ : Assignment) : Can := ⟨side U V false t σ,empty _ _ _ _ _⟩

theorem sandwich (m : ∀ j q, V j q → U j q) (t σ x) :
    (side U V true t σ x → holds U t σ x) ∧ (holds U t σ x → side U V false t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨id,id⟩
  | arr a b l r =>
    exact ⟨fun f y c h => (r _ _).1 (f y c ((l _ _).2 h)),
      fun f y c h => (r _ _).2 (f y c ((l _ _).1 h))⟩
  | all a h =>
    exact ⟨fun f j o q g => (h _ _).1 (f j o q g),
      fun f j o q g => (h _ _).2 (f j o q (m _ _ g))⟩

theorem shift (U V z t k q σ) :
    side U V z (Ty.liftAt k t) (extendAt k q σ) = side U V z t σ := by
  induction t generalizing z k σ with
  | var j =>
    funext x; simp only [Ty.liftAt,side,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr _ _ l r => funext x; simp only [Ty.liftAt,side,l,r]
  | all _ h => funext x; simp only [Ty.liftAt,side,← next,h]

/-- A candidate between the two readings suffices for a type argument. -/
theorem substitute {q : Can} (t k a σ x)
    (lo : ∀ y, side U V true a σ y → q.holds y)
    (hi : ∀ y, q.holds y → side U V false a σ y) :
    (side U V true (Ty.put k a t) σ x → side U V true t (extendAt k q σ) x) ∧
    (side U V false t (extendAt k q σ) x → side U V false (Ty.put k a t) σ x) := by
  induction t generalizing k a σ x with
  | var j =>
    by_cases h : j < k
    · simp [Ty.put,side,extendAt,h]
    by_cases e : j = k
    · subst j; simpa [Ty.put,side,extendAt] using And.intro (lo x) (hi x)
    simp [Ty.put,side,extendAt,h,e]
  | arr a b l r =>
    rw [Ty.put]
    exact ⟨fun f y c h => (r _ _ _ _ lo hi).1 (f y c ((l _ _ _ _ lo hi).2 h)),
      fun f y c h => (r _ _ _ _ lo hi).2 (f y c ((l _ _ _ _ lo hi).1 h))⟩
  | all t h =>
    have go (r : Can) := h (k+1) (a.liftAt 0) (extendAt 0 r σ)
    simp only [shift,next] at go
    rw [Ty.put]
    exact ⟨fun f j o r g => (go r _ lo hi).1 (f j o r g),
      fun f j o r g => (go r _ lo hi).2 (f j o r g)⟩

theorem mono {q r : Can} (sub : ∀ x, q.holds x → r.holds x) (U V z t σ k x) :
    (sign true k t → side U V z t (extendAt k q σ) x → side U V z t (extendAt k r σ) x) ∧
    (sign false k t → side U V z t (extendAt k r σ) x → side U V z t (extendAt k q σ) x) := by
  induction t generalizing z σ k x with
  | var i =>
    by_cases h : i = k
    · subst i
      simp only [sign,side,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _,fun s => False.elim (by have := s trivial; contradiction)⟩
    simp [sign,side,extendAt,h]
  | arr _ _ l r =>
    exact ⟨fun p f y c a => (r _ _ _ _).1 p.2 (f y c ((l _ _ _ _).2 p.1 a)),
      fun p f y c a => (r _ _ _ _).2 p.2 (f y c ((l _ _ _ _).1 p.1 a))⟩
  | all _ h =>
    constructor <;> intro p f j o a g <;> rw [← next] <;>
      first | exact (h _ _ _ _).1 p (by rw [next]; exact f j o a g)
            | exact (h _ _ _ _).2 p (by rw [next]; exact f j o a g)

end F17.BoundArguments
