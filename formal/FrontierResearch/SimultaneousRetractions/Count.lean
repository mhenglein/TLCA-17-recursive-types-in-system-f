import FrontierResearch.ContinuumRequests.Request

/-! Finite graph observations have a countable code. Use Cantor's
diagonal directly, without any hypothesis on the continuum. -/
namespace F17.SimultaneousRetractions
open Pure.Model

abbrev Colour := Nat → Prop

def pair (a b : Nat) := (a+b)*(a+b)+a

theorem less {a b c d} (k : a+b < c+d) : pair a b < pair c d := by
  have g := Nat.mul_le_mul (show a+b+1 ≤ c+d from k) (show a+b+1 ≤ c+d from k)
  rw [Nat.add_mul _ 1,Nat.mul_add _ _ 1,Nat.one_mul,Nat.mul_one] at g
  unfold pair
  omega

theorem parts {a b c d} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have l : a+b = c+d := Nat.le_antisymm
    (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (less h) e.symm))
    (Nat.le_of_not_gt (fun h => Nat.ne_of_lt (less h) e))
  unfold pair at e
  rw [l] at e
  omega

mutual
def token : Tok → Nat
  | .ground => 0
  | .arr l a => pair (list l) (token a) + 1
def list : List Tok → Nat
  | [] => 0
  | t::l => pair (token t) (list l) + 1
end

theorem unique (l : List Tok) : ∀ r, list l = list r → l = r := by
  induction l using Tok.rec_1 (motive_1 := fun t => ∀ u, token t = token u → t = u) with
  | ground u h => cases u <;> simp [token] at *
  | arr l a ih ig u h =>
    cases u with
    | ground => simp [token] at h
    | arr r b =>
      obtain ⟨f,g⟩ := parts (Nat.succ.inj h)
      rw [ih _ f,ig _ g]
  | nil => intro r; cases r <;> simp [list]
  | cons t m ih ig =>
    intro r h
    cases r with
    | nil => simp [list] at h
    | cons a l =>
      obtain ⟨f,g⟩ := parts (Nat.succ.inj h)
      rw [ih _ f,ig _ g]

theorem collision (f : Colour → Nat) : ∃ i j, i ≠ j ∧ f i = f j := by
  apply Classical.byContradiction
  intro none
  let d : Colour := fun n => ∀ i, f i = n → ¬ i n
  have h : d (f d) := by
    intro i e
    have t : i = d := Classical.byContradiction fun ne => none ⟨i,d,ne,e⟩
    subst i
    exact fun p => p d rfl p
  exact h d rfl h

end F17.SimultaneousRetractions
