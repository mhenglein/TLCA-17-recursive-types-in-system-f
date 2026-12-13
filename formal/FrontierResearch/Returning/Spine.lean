import FrontierResearch.Binder.Bound

namespace F17.Returning
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)


def endsAt (j : Nat) : Ty → Bool
  | .var i => i == j
  | .arr _ b => endsAt j b
  | .all b => endsAt (j+1) b

theorem liftResult (t : Ty) {j k} (h : j < k) :
    endsAt j (t.liftAt k) = endsAt j t := by
  induction t generalizing j k with
  | var i =>
    simp only [Ty.liftAt,endsAt]
    split
    · rfl
    · rw [beq_eq_false_iff_ne.mpr (show i+1 ≠ j by omega),
        beq_eq_false_iff_ne.mpr (show i ≠ j by omega)]
  | arr _ _ _ ih => exact ih h
  | all _ ih => exact ih (Nat.succ_lt_succ h)

theorem fresh (t : Ty) (j) : endsAt j (t.liftAt j) = false := by
  induction t generalizing j with
  | var i =>
    simp only [Ty.liftAt]
    split
    · simp [endsAt,show i ≠ j by omega]
    · simp [endsAt,show i+1 ≠ j by omega]
  | arr _ _ _ ih => exact ih _
  | all _ ih => exact ih _

def cost : Ty → Nat
  | .var _ => 0
  | .arr _ b => cost b
  | .all b => if endsAt 0 b then cost b else cost b + 1

theorem costLift (t : Ty) (j) : cost (t.liftAt j) = cost t := by
  induction t generalizing j with
  | var i => simp only [Ty.liftAt]; split <;> rfl
  | arr _ _ _ ih => exact ih _
  | all b ih => simp only [Ty.liftAt,cost,liftResult b (Nat.zero_lt_succ j),ih]

@[simp] theorem costP (t) : cost (P t) = cost t + 1 := by
  simp [P,cost,endsAt,fresh,costLift]

/-- At sign p all binders must return their own variable. -/
def vary : Bool → Ty → Prop
  | _, .var _ => True
  | p, .arr a b => vary (!p) a ∧ vary p b
  | p, .all b => (p = true → endsAt 0 b = true) ∧ vary p b

def eligible : Ty → Prop
  | .var _ => True
  | .arr a b => vary false a ∧ eligible b
  | .all b => eligible b

abbrev check (W : World) := holds (tests W False)
abbrev every := Tags.allTags

theorem automatic {W} {σ : Assignment} {j t} (r : endsAt j t = true) (e : σ j = total) (x) :
    check W t σ x := by
  induction t generalizing σ j x with
  | var i =>
    simp [endsAt] at r
    subst i
    change (σ j).holds x
    rw [e]; exact trivial
  | arr _ _ _ ih => intro u _ _; exact ih r e _
  | all b ih =>
    intro i c _
    exact ih (j := j+1) r (σ := extendAt 0 c σ) e _

theorem variance (W : World) (w₀ : W 0) (t σ x) :
    (vary false t → check every t σ x → check W t σ x) ∧
    (vary true t → check W t σ x → check every t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨fun _ e => e,fun _ e => e⟩
  | arr a b ha hb =>
    constructor
    · intro p h u hu m
      exact (hb _ _).1 p.2 (h u hu ((ha _ _).2 p.1 m))
    · intro p h u hu m
      exact (hb _ _).2 p.2 (h u hu ((ha _ _).1 p.1 m))
  | all b hb =>
    constructor
    · intro p h i c m
      exact (hb _ _).1 p.2 (h i c ⟨trivial,m.2⟩)
    · intro p h i c m
      by_cases w : W i
      · exact (hb _ _).2 p.2 (h i c ⟨w,m.2⟩)
      · rcases m.2 with z|rfl|⟨bad,_⟩
        · subst i; exact False.elim (w w₀)
        · exact automatic (p.1 rfl) rfl _
        · contradiction

theorem support {t σ x} (p : eligible t) (bad : ¬ check every t σ x) :
    ∃ us : List Nat, us.length ≤ cost t ∧
      ∀ W : World, W 0 → (∀ i ∈ us, W i) → ¬ check W t σ x := by
  induction t generalizing σ x with
  | var => exact ⟨[],Nat.le_refl 0,fun _ _ _ => bad⟩
  | arr a b _ hb =>
    by_cases k : ∃ u, good u ∧ check every a σ u ∧ ¬ check every b σ (act x u)
    · obtain ⟨u,hu,v,e⟩ := k
      obtain ⟨us,m,l⟩ := hb p.2 e
      exact ⟨us,m,fun W w q y => l W w q (y u hu ((variance W w a σ u).1 p.1 v))⟩
    · exact False.elim (bad (fun u hu v => Classical.byContradiction
        (fun e => k ⟨u,hu,v,e⟩)))
  | all b hb =>
    by_cases k : ∃ i c, tests every False i c ∧
        ¬ check every b (extendAt 0 c σ) (act x (diag (codes.get i)))
    · obtain ⟨i,c,s,e⟩ := k
      obtain ⟨us,m,l⟩ := hb p e
      rw [cost]
      split
      · rename_i a
        rcases s.2 with z|rfl|⟨no,_⟩
        · subst i
          exact ⟨us,m,fun W w q y => l W w q (y 0 c (anyZero w False c))⟩
        · exact False.elim (e (automatic a rfl _))
        · contradiction
      · exact ⟨i :: us,Nat.succ_le_succ m,fun W w q y =>
          l W w (fun _ v => q _ (List.mem_cons_of_mem _ v)) (y i c ⟨q i (by simp),s.2⟩)⟩
    · exact False.elim (bad (fun i c s => Classical.byContradiction
        (fun e => k ⟨i,c,s,e⟩)))

end F17.Returning
