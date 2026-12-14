import FrontierResearch.DelayedInput.Candidates

namespace F17.DelayedInput
open Pure.Model Tags

abbrev Types := Nat → FamilyAt
def add (k : Nat) (c : FamilyAt) (σ : Types) : Types := fun i =>
  if i < k then σ i else if i = k then c else σ (i-1)

theorem swap (k c q σ) :
    add (k+1) c (add 0 q σ) = add 0 q (add k c σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp [add]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => simp

def read : Ty → Types → FamilyAt
  | .var i, σ => σ i
  | .arr a b, σ => arr (read a σ) (read b σ)
  | .all b, σ => all (fun c => read b (add 0 c σ))

theorem lift (t k c σ) : read (Ty.liftAt k t) (add k c σ) = read t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt, read,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,read,ha,hb]
  | all b hb => simp only [Ty.liftAt,read,← swap,hb]

theorem put (t k u σ) :
    read (Ty.put k u t) σ = read t (add k (read u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,read,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,read,add]
    · simp [Ty.put,read,add,h,e]
  | arr a b ha hb => simp only [Ty.put,read,ha,hb]
  | all b hb => simp only [Ty.put,read,hb,lift,swap]

def FitsAt (σ : Types) (i : Nat) (Γ : List Ty) (ρ : Env) :=
  ∀ j a, Γ[j]? = some a → (read a σ).mem i (ρ j)

theorem typed {n Γ m t} (h : Has n Γ m t) {ξ ρ σ i}
    (g : Valid ξ) (r : Valid ρ) (l : Allowed codes legal ξ) (p : FitsAt σ i Γ ρ) :
    (read t σ).mem i (val m ξ ρ) := by
  induction h generalizing ξ ρ σ i with
  | var h => exact p _ _ h
  | app _ _ hf hx => exact (hf g r l p).2 i (Nat.le_refl _) _ (hx g r l p)
  | @lam n Γ a b m _ _ hb =>
    refine ⟨closedVal _ g r,?_⟩
    intro j ij x q
    have hx := (read a σ).closed q
    rw [val,eval (finVal _ (fixed ξ) (change ρ)) hx]
    apply hb g (r.pushD hx) l
    intro k t h
    cases k with
    | zero => simp at h; subst t; exact q
    | succ k => exact (read t σ).up ij (p k t h)
  | @inst n Γ f a b hf _ ih =>
    obtain ⟨j,hj,e⟩ := allowedTag (show legal 0 from .inl rfl) l a
    rw [val,e,put]
    exact (ih g r l p).2 j hj _
  | gen _ hb =>
    refine ⟨closedVal _ g r,?_⟩
    intro j hj c
    rw [val,eval (finVal _ (change ξ) (fixed ρ)) (codes.valid j)]
    apply hb (g.pushD (codes.valid j)) r
    · intro k
      cases k with
      | zero => exact ⟨j,hj,rfl⟩
      | succ k => exact l k
    · intro k a ha
      rw [List.getElem?_map] at ha
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [lift]
      exact p k b hb'

end F17.DelayedInput
