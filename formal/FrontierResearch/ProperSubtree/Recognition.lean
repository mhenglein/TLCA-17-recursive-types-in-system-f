import FrontierResearch.ProperSubtree.Patterns

/-! Finite information needed to recognize a selected closed tag.
This is a congruence of closed fillings. The raw term model still
uses full structural codes, including for non-singleton environments. -/
namespace F17.ProperSubtree.Recognition
open Pure.Model Diagonal

def same (L : List Ty) (a b : Ty) := ∀ t ∈ L, a = t ↔ b = t
def complete (L : List Ty) := ∀ t ∈ L, covers (fun _ u => u ∈ L) true t

theorem refl (L a) : same L a a := fun _ _ => Iff.rfl

theorem keep {L τ ρ} (v : legal τ) (h : ∀ j, same L (τ j) (ρ j)) (a d p)
    (z : (fill τ a d).ok 0 → fill τ a d ∈ L)
    (u : covers (fun _ t => t ∈ L) p (fill τ a d)) :
    fill ρ a d = fill τ a d := by
  induction a generalizing d p with
  | var i =>
    by_cases k : i < d
    · simp [fill,k]
    simp only [fill,k,↓reduceIte] at z ⊢
    exact (h _ _ (z (v _))).mp rfl
  | arr a b l r =>
    rw [fill,fill,l _ _ u.1.1 u.1.2,r _ _ u.2.1 u.2.2]
  | all a j => exact congrArg Ty.all (j _ _ u.1 u.2)

theorem filling {L τ ρ} (k : complete L) (v : legal τ) (w : legal ρ)
    (h : ∀ j, same L (τ j) (ρ j)) (a d) : same L (fill τ a d) (fill ρ a d) := by
  intro t m
  constructor
  · rintro rfl
    exact keep v h a d true (fun _ => m) (k _ m)
  rintro rfl
  exact keep w (ρ := τ) (L := L) (fun j _ b => (h j _ b).symm) a d true
    (fun _ => m) (k _ m)

theorem put {τ} (v : legal τ) (a b) :
    fill τ (Ty.put 0 b a) 0 = fill (Diagonal.extend (fill τ b 0) τ) a 0 := by
  have l : legal (Diagonal.extend (fill τ b 0) τ) := by
    intro i
    cases i with
    | zero => exact filledClosed v _ _
    | succ i => exact v i
  have e := tagPut a b 0 (coded τ)
  rw [packed v,packed v,insert_zero,envEq,packed l] at e
  exact (hit _ _).mp (show code (fill τ (Ty.put 0 b a) 0)
    (key (fill (Diagonal.extend (fill τ b 0) τ) a 0)) from e ▸ Ent.refl)

/-- A type application can retain the tag of each listed type and
one other class, even if its argument contains free variables. -/
theorem substitute {L τ} (k : complete L) (v : legal τ) (a b c)
    (h : same L (fill τ b 0) (fill τ c 0)) :
    same L (fill τ (Ty.put 0 b a) 0) (fill τ (Ty.put 0 c a) 0) := by
  rw [put v,put v]
  have l (t) : legal (Diagonal.extend (fill τ t 0) τ) := by
    intro i
    cases i with
    | zero => exact filledClosed v _ _
    | succ i => exact v i
  apply filling k (l b) (l c)
  intro j
  cases j with
  | zero => exact h
  | succ j => exact refl _ _

end F17.ProperSubtree.Recognition
