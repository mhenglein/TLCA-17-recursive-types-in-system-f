import Raise
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

/-- An odd test can be confined to the forward reach of one of its positives.
Extend a vanishing prefix. Removing an even subtest that keeps
the first one makes that prefix longer. -/
theorem pivot {t n m hist lo w bits} (f : Forest t n m hist)
    (valid : ClosedBits t hist 0 bits) (rng : RangeList lo n w) (odd : sumBits bits w = true) :
    ∃ r c, r < n ∧ bits r = true ∧ ClosedBits t hist 0 c ∧ sumBits c w = true ∧
      ∀ i, i < n → c i = true → Forward t hist 0 r i := by
  suffices ∀ fuel r u, n ≤ r + fuel → ClosedBits t hist 0 u → sumBits u w = true →
      (∀ i, i < n → u i = true → bits i = true) → (∀ i, i < r → u i = false) →
      ∃ j c, j < n ∧ bits j = true ∧ ClosedBits t hist 0 c ∧ sumBits c w = true ∧
        ∀ i, i < n → c i = true → Forward t hist 0 j i from
    this n 0 bits (by omega) valid odd (by simp) (by intros; omega)
  intro fuel
  induction fuel with
  | zero =>
    intro r u bound _ on _ zero
    obtain ⟨i,_,hi,yes⟩ := someBit rng on
    rw [zero i (by omega)] at yes
    contradiction
  | succ _ ih =>
    intro r u bound col on sub zero
    obtain ⟨i,_,hi,hit⟩ := someBit rng on
    have rn : r < n := by
      by_cases lt : i < r
      · rw [zero i lt] at hit; contradiction
      omega
    by_cases yes : u r = true
    case neg =>
      apply ih (r+1) u (by omega) col on sub
      intro j lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|lt
      · simpa using yes
      exact zero _ lt
    obtain ⟨c,legal,fix,support⟩ := sweep (limit:=r+1) (P:=Forward t hist 0 r) f col
      (by
        intro j _ hj h
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
        · exact .refl
        rw [zero j lt] at h
        contradiction)
      (fun _ _ _ l edge le path => .step path l edge le)
    cases test : sumBits c w with
    | true =>
      exact ⟨r,c,rn,sub r rn yes,legal,test,fun j lt h => (support j (Nat.zero_le _) lt h).2⟩
    | false =>
      apply ih (r+1) (fun j => u j ^^ c j) (by omega)
      · intro a g born x y l h p q
        simp only [col _ _ born _ _ l h p q,legal _ _ born _ _ l h p q]
      · rw [sum_add,on,test]; rfl
      · intro j lt e
        apply sub j lt
        cases h : c j with
        | true => exact (support j (Nat.zero_le _) lt h).1
        | false => simpa [h] using e
      · intro j lt
        simp [fix j lt]

#print axioms sweep
#print axioms pivot
end Cut17.Numbered.Shadow
