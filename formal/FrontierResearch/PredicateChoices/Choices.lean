import FrontierResearch.PredicateChoices.Step

namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (Can Assignment extendAt ap cp cb bot)
open CarrierAmplification (copy copyAt)

variable {W : Policy} {K : Matrix} {d : Nat} (w : exactLabels W d K) (u : ∀ q, W vv q)

theorem constant {q : Can} {x : D} (σ : Assignment) (t : ∀ q, W vv q) :
    holds W (B 0) (extendAt 0 q σ) (copy x) ↔ q.holds x := by
  constructor
  · intro h
    have a := h vv validVV _ (t Tags.tiny) bot cb rfl
    rwa [copyAt _ _ cb] at a
  intro h i _ y _ a c _
  rw [copyAt _ _ c]
  exact h

include w u

theorem choices (r A z σ) : reaches W d r A z σ ↔ win K z r A := by
  induction r generalizing A σ with
  | zero =>
    rw [win]
    constructor
    · rintro ⟨q,a,b,c⟩
      rcases (w 0 q).mp a with rfl|⟨L,t,k,rfl⟩
      · exact False.elim (noFull _ _ _ b)
      have l := (constant σ u).mp c
      have eq : z = t := Subtype.ext ((promptAt _ _ _ _).mp l)
      subst t
      exact ⟨L,atEnd.mp b,k⟩
    rintro ⟨L,a,k⟩
    exact ⟨terminal d L z,(w _ _).mpr (Or.inr ⟨L,z,k,rfl⟩),atEnd.mpr a,
      (constant σ u).mpr ((promptAt _ _ _ _).mpr rfl)⟩
  | succ r ih =>
    rw [win]
    constructor
    · rintro ⟨q,a,b,c⟩
      obtain ⟨L,rfl⟩ := (w _ _).mp a
      rw [unroll,ih] at c
      exact ⟨L,(next (Nat.le_succ _)).mp b,c⟩
    rintro ⟨L,a,k⟩
    refine ⟨U d (r+1) L,(w _ _).mpr ⟨_,rfl⟩,(next (Nat.le_succ _)).mpr a,?_⟩
    rwa [unroll,ih]

theorem fails (r A z σ) :
    holds W (B (r+1)) (extendAt 0 (U d (r+1) A) σ) (payloadAt (r+1) z.1) ↔
      ¬ win K z r A := by
  rw [unroll,choices w u]

end F17.PredicateChoices
