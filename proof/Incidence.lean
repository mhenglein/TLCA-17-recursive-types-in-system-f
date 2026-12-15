import Numbered
import Observation
import Source

open F17
namespace Cut17

/-- Only a slot free in the written type is an incidence. The
    expression supplied at that slot is intentionally absent. -/
def slotAt (d : Ty) (env : List Nat) (i : Nat) : Prop :=
  let rec seen : Ty → Nat → Prop
    | .var x, k => k ≤ x ∧ env[x-k]? = some i
    | .arr s t, k => seen s k ∨ seen t k
    | .all s, k => seen s (k+1)
  seen d 0

theorem older {d w n i} (lt : i ≠ n) (h : slotAt d (n::w) i) :
    slotAt (.all d) w i := by
  suffices p : ∀ a k, slotAt.seen (n::w) i a k → slotAt.seen w i a (k+1) from p d 0 h
  intro a
  induction a with
  | var x =>
    intro k a
    simp only [slotAt.seen] at *
    obtain ⟨l,e⟩ := a
    by_cases eq : x = k
    · simp [eq] at e; omega
    refine ⟨by omega,?_⟩
    rw [show x-k = (x-(k+1))+1 by omega] at e
    exact e
  | arr s t ih jh => exact fun k h => Or.imp (ih k) (jh k) h
  | all d ih => exact fun k => ih (k+1)

abbrev Word := List Nat

theorem best (w : Word) (l : List Word) :
    ∃ b ∈ w :: l, ∀ a ∈ w :: l, a ≤ b := by
  induction l generalizing w with
  | nil => exact ⟨w, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb, dom⟩ := ih x
    rcases List.le_total w b with h | h
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | k
      · exact h
      · exact dom a k
    · refine ⟨w, List.mem_cons_self, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | k
      · exact List.le_refl _
      · exact List.le_trans (dom a k) h

theorem longer (w : Word) (i : Nat) : w < w ++ [i] := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih

end Cut17
