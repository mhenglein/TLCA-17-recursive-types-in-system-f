import FrontierResearch.PredicateChoices.Least

namespace F17.PredicateChoices

def put (A : Table) (j : Nat) (q : Value → Prop) : Table :=
  fun i => if i = j then q else A i

/-- This version chooses one predicate per move, with no conditions
on the new choice. The outermost assignment fixes all higher rows. -/
def move (K : Matrix) (z : Value) : Nat → Table → Prop
  | 0, A => ∃ q, K (put A 0 q) z
  | m+1, A => ∃ q, ¬ move K z m (put A (m+1) q)

theorem agreePut (A j q) : agree (j+1) A (put A j q) := by
  intro i k x
  simp [put,show i ≠ j by omega]

theorem stable {A B r} (k : agree (r+1) A B) (K z) : win K z r A ↔ win K z r B := by
  have same (L) : agree (r+1) A L ↔ agree (r+1) B L :=
    ⟨fun a i j x => (k i j x).symm.trans (a i j x),
     fun a i j x => (k i j x).trans (a i j x)⟩
  cases r <;> simp only [win,same]

theorem refineRow {r A B} (p : agree (r+1) A B) : agree r (put A r (B r)) B := by
  intro i k x
  by_cases v : i = r
  · subst i; simp [put]
  simp only [put,if_neg v]
  exact p i (by omega) x

theorem single (K z r A) : win K z r A ↔ move K z r A := by
  induction r generalizing A with
  | zero =>
    constructor
    · rintro ⟨L,a,b⟩
      have e : put A 0 (L 0) = L :=
        funext fun i => funext fun x => propext (refineRow a i (Nat.zero_le _) x)
      exact ⟨_,e.symm ▸ b⟩
    rintro ⟨q,g⟩
    exact ⟨_,agreePut A 0 q,g⟩
  | succ r t =>
    constructor
    · rintro ⟨L,a,b⟩
      exact ⟨L (r+1),fun k => b ((stable (refineRow a) K z).mp ((t _).mpr k))⟩
    rintro ⟨q,g⟩
    exact ⟨_,agreePut _ _ q,fun k => g ((t _).mp k)⟩

theorem expanded (K m z) : demand K m z ↔ ∀ A, move K z m A :=
  forall_congr' (fun _ => single K z m _)

end F17.PredicateChoices
