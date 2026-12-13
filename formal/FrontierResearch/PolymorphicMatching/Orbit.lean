import FrontierResearch.PolymorphicMatching.Paths

namespace F17.Paths
open Pure.Model
variable {n : Nat} {t : Ty} {p l r : Tm}

theorem peel (q : Pair n t p l r) {b d : Bool} {a c : Tok}
    (e : Ent (tag q b a) (tag q d c)) : b = d ∧ Ent a c := by
  have h := reflect q 1 (b,()) (d,()) a c e
  exact ⟨congrArg Prod.fst h.1,h.2⟩

/-- One seed in the opposite branch, then iterate just one map. -/
noncomputable def orbit (q : Pair n t p l r) (b : Bool) (a : Tok) : Nat → Tok
  | 0 => tag q (!b) a
  | i+1 => tag q b (orbit q b a i)

theorem antichain (q : Pair n t p l r) (b : Bool) (a : Tok) (i j : Nat)
    (e : Ent (orbit q b a i) (orbit q b a j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [orbit,orbit] at e
      have h := (peel q e).1
      cases b <;> contradiction
  | succ i ih =>
    cases j with
    | zero =>
      rw [orbit,orbit] at e
      have h := (peel q e).1
      cases b <;> contradiction
    | succ j =>
      rw [orbit,orbit] at e
      exact congrArg Nat.succ (ih j (peel q e).2)

end F17.Paths
