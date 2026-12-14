import FrontierResearch.ErasedArguments.Intervals

/-! At full height the very same open term carries a passing top
graph to one passing after the interchange. Only the outer coordinate
is changed in the resulting row. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)


theorem below {w k ρ} (p : ready w k ρ) {ξ}
    (g : good ξ) (q : good ρ) (u r) {f} (c : valid f)
    {i} (l : ¬ on w r i) :
    runAt u k r ξ ρ f i = f i := by
  induction u generalizing k ξ ρ f with
  | var j => rw [runLeaf _ _ _ _ _ c]
  | all b h =>
    apply applyExt _ (runValid g q _ _ _ _) c
    intro x v
    rw [runAll _ _ _ _ _ c v]
    exact h (p.push _) (g.ext v) (q.ext c) (actValid c _)
  | arr a b _ _ => exact off p g q _ _ _ c l

def full (m n : Nat) : Window := ⟨m,n,0⟩

theorem unaltered (m n t) {x} (c : valid x) :
    same n (alter (full m n) t x) x := by
  intro i l
  exact below (readyArgs _) clean (argsGood _) t _ c (by simpa [on,full])

structure Plans where
  levels : Nat → Bool → Plan
  children : ∀ i b j, sub [j] (levels (i+1) b) = levels i j
  paired : ∀ i b, swap (levels (i+1) b []) = levels (i+1) (!b) []

variable (W : Plans)

theorem choices {i b x C} (h : choice (i+1) (W.levels (i+1) b) x C) :
    choice (i+1) (W.levels (i+1) (!b)) x (swap C) := by
  rcases h with l|⟨l,rfl⟩
  · exact .inl l
  exact .inr ⟨l,W.paired i b⟩

theorem paths (i b v) (l : List.length v ≤ i) :
    ∃ j, sub v (W.levels i b) = W.levels (i-v.length) j ∧
      sub (flip v) (W.levels i (!b)) = W.levels (i-v.length) (!j) := by
  induction v generalizing i b with
  | nil => exact ⟨b,rfl,rfl⟩
  | cons j v ih =>
    cases i with
    | zero => simp at l
    | succ i =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      have q (a c : Bool) p : sub (a::p) (W.levels (i+1) c) = sub p (W.levels i a) := by
        rw [← W.children i c a,subSub]; rfl
      rw [q,show flip (j::v) = (!j)::flip v by rfl,q]
      exact ih i j (by simpa using l)

theorem moves {m n k ρ} (p : ready (full m n) k ρ) {ξ}
    (g : good ξ) (q : good ρ) (u r) {f} (c : valid f)
    {i} (l : on (full m n) r i) (d : m * (r + depth u) < n) {b σ}
    (z : top i (W.levels i b) u σ (f i)) :
    top i (W.levels i (!b)) u (exchange σ) (runAt u k r ξ ρ f i) := by
  induction u generalizing k r ξ ρ f i b σ with
  | var j =>
    rw [runLeaf _ _ _ _ _ c]
    exact z
  | all u h =>
    intro x C cx choice
    change top i _ u _ (act (runAt _ _ _ _ _ _) x i)
    rw [runAll _ _ _ _ _ c cx]
    cases i with
    | zero =>
      simp only [on,full,Nat.zero_add] at l
      rw [Nat.mul_add] at d
      omega
    | succ i =>
      have w := z x (swap C) cx (by simpa using choices W choice)
      have a := h (p.push _) (g.ext cx) (q.ext c) r (actValid c _) l d w
      rwa [exchangeFront,swapSwap] at a
  | arr a u left right =>
    rw [depth] at d
    have da := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m
      (Nat.add_le_add_left (Nat.le_max_left (depth a+1) (depth u)) r)) d
    have du := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m
      (Nat.add_le_add_left (Nat.le_max_right (depth a+1) (depth u)) r)) d
    intro x cx px
    change top i _ u _ (act (runAt _ _ _ _ _ _) x i)
    have p' := (p.push f).push x
    have q' := (q.ext c).ext cx
    rw [fire p g q _ _ _ c cx l]
    apply right p' g q' _ (actValid c _) l du
    apply z _ (keepValid (runValid g q' _ _ _ _) _ _)
    intro v hv
    rw [keep]
    split
    · rename_i ls
      obtain ⟨j,s,eq⟩ := paths W i b v hv
      have y := px (flip v) (by rw [flipLen]; exact hv)
      simp only [build,flipLen,eq] at y
      have h := left p' g q' (r+1) cx ls
        (by rw [show r+1+depth a = r+(depth a+1) by omega]; exact da) y
      rw [Bool.not_not,exchangeView,reversible,← s] at h
      exact h
    exact Tags.Can.base _

theorem shift {m n u x} (c : valid x) (d : m * depth u < n) (b : Bool)
    (z : J n (W.levels n b) u (x n)) :
    J n (W.levels n (!b)) u (alter (full m n) u x n) :=
  moves W (readyArgs _) clean (argsGood _) u 0 c
    (by simp [on,full]) (by simpa using d) (σ := init) z

end F17.ErasedArguments
