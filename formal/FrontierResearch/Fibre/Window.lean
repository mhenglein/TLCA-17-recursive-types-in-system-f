import FrontierResearch.Fibre.Body

namespace F17.Fibre
open Pure.Model Square
open Tags (codes bot cb ap apBot point cp absD closedAp)

def guard (n : Nat) (x : D) := absD (watch n x)

theorem guardClosed (n) {x} (hx : Closed x) : Closed (guard n x) :=
  guards (v := diag x) (fun _ => hx) n .a

theorem onTag (n x) : ap (guard n x) (codes.get (n+1)) = x :=
  congrFun (hit n (diag x)) .a

theorem offTag (n x i) (h : i ≠ n+1) : ap (guard n x) (codes.get i) = bot :=
  congrFun (skipAt n (diag x) i h) .a

/-- A baseline with one extra finite observation. Masking exposes an
arbitrary value to that observation while passing the baseline. -/
structure Window (t : Ty) where
  base : Assignment
  R : Rel
  rows : Few R
  high : R hi hi
  diff : ¬ R hi bot
  read : D → D
  mask : D → D
  readClosed : ∀ {x}, Closed x → Closed (read x)
  maskClosed : ∀ {x}, Closed x → Closed (mask x)
  zero : read bot = bot
  empty : mask bot = bot
  back : ∀ x, read (mask x) = x
  safe : ∀ x : Row, holds (policy False) t base (fun j => mask (x j))
  split : ∀ x, holds (policy False) t base x →
    (holds (policy True) t σ x ↔ R (read (x .a)) (read (x .b)))

theorem endTotal {ρ : Assignment} {j t} (r : Returning.endsAt j t = true)
    (e : ρ j = total) (x) : holds (policy False) t ρ x := by
  induction t generalizing ρ j x with
  | var i =>
    simp [Returning.endsAt] at r
    subst i
    change (ρ j).holds x
    rw [e]; exact trivial
  | arr a b _ ih => intro u _ _; exact ih r e _
  | all b ih =>
    intro i c _
    exact ih (j := j+1) r (ρ := extendAt 0 c ρ) e _

theorem Body.plain {t} (p : Body t) : Nonempty (Window t) := by
  obtain ⟨R,r,s⟩ := p.finite
  have tot (x) : holds (policy False) t (fun _ => total) x := by
    clear s
    induction p generalizing x with
    | var => exact trivial
    | arr _ _ _ ih => intro u _ _; exact ih _
    | poly _ ih => rw [polyTest]; intro i _ u _; exact ih _
  exact ⟨⟨fun _ => total,R,r,(s _).mp p.high,fun h => p.diff ((s _).mpr h),
    id,id,fun h => h,fun h => h,rfl,rfl,fun _ => rfl,tot,fun x _ => s x⟩⟩

theorem inserted : extendAt 0 bits σ = σ := by
  funext i; cases i <;> rfl

/-- A single extra test suffices. Old obligations need only transfer
from the baseline to the full policy. -/
theorem maskedWith {t} (rt : Returning.endsAt 0 t = true)
    (transfer : ∀ ρ x, holds (policy False) t ρ x → holds (policy True) t ρ x)
    (finite : ∃ R, Few R ∧ ∀ x, holds (policy True) t σ x ↔ R (x .a) (x .b))
    (high : holds (policy True) t σ (diag hi))
    (diff : ¬ holds (policy True) t σ (two hi bot)) :
    Nonempty (Window (.all t)) := by
  obtain ⟨R,r,s⟩ := finite
  refine ⟨⟨σ,R,r,(s _).mp high,fun h => diff ((s _).mpr h),
    fun x => ap x (codes.get 3),guard 2,fun h => closedAp h _,guardClosed 2,apBot _,
    funext (fun _ => propext ⟨And.right,False.elim⟩),
    onTag 2,?_,?_⟩⟩
  · intro x i c allowed
    change holds _ _ _ (act (guardAt 2 x) (diag (codes.get i)))
    by_cases e : i = 2+1
    · subst i
      rcases allowed.2 with bad|rfl|bad
      · contradiction
      · exact endTotal rt rfl _
      · exact False.elim bad.1
    · rw [skipAt _ _ _ e]
      exact basic _ _ _
  · intro x h
    constructor
    · intro q
      have e := q 3 bits ⟨Nat.le_refl _,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩
      rw [inserted] at e
      exact (s _).mp e
    · intro q i c u
      rcases u with ⟨w,a|a|⟨_,rfl,rfl⟩⟩
      · exact transfer _ _ (h i c ⟨w,Or.inl a⟩)
      · exact transfer _ _ (h i c ⟨w,Or.inr (Or.inl a)⟩)
      · rw [inserted]
        exact (s _).mpr q

theorem Body.masked {t} (p : Body t) (rt : Returning.endsAt 0 t = true) :
    Nonempty (Window (.all t)) :=
  maskedWith rt (fun ρ x => (p.same ρ x).mp) p.finite p.high p.diff

end F17.Fibre
