import FrontierResearch.Interaction.Action

/-! A single answer candidate tests all finite predecessor counts. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott Pure.Model Tags
open Axes (act Pass)

def strip (p : Tm) : Nat → D → D
  | 0, y => y
  | i+1, y => strip p i (act p y)

def lower (c) := act c bot
def safe (c p : Tm) (y : D) := ∀ i,
  strip p i y = bot ∨ Height.sub (lower c) (strip p i y)

theorem under (c y) : Height.sub (lower c) (act c y) :=
  (Height.sub.refl (Raw.value c)).app (fun _ h => False.elim h)

theorem forever {p : Tm} {y} (h : act p y = y) (i) : strip p i y = y := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [strip,h,ih]

variable {n c d} (q : Embeds 0 (G n) n c d)
include q

theorem emptyPred : act (pred n c d) bot = bot := by
  apply Axes.eqOfBoth _ (fun _ h => False.elim h)
  have u : Height.sub bot (ap (Raw.value (succ n c)) bot) := fun _ h => False.elim h
  have h := (Height.sub.refl (Raw.value (pred n c d))).app u
  rw [Scott.cancel q cb] at h
  exact h

theorem base : safe c (pred n c d) bot :=
  fun _ => Or.inl (forever (emptyPred q) _)

theorem start : safe c (pred n c d) (Raw.value (zero n c)) := by
  have h : act (pred n c d) (Raw.value (zero n c)) = Raw.value (zero n c) :=
    sound (atZero q) Raw.valid Raw.valid
  intro i
  rw [forever h]
  exact Or.inr (under c _)

def answers : Can := ⟨safe c (pred n c d),base q⟩

/-- When testing X, u takes every passing X to a safe answer.
At G(X), specialize at the entire answer candidate again. -/
theorem stable :
    holds codes Axes.only (Hidden.step Hidden.g) (extendAt 0 (answers q) Axes.env)
      (Raw.value (algebra n c)) := by
  rintro _ (rfl : _ = 0) t u hu a p hp g
  change safe c (pred n c d) (runStep n c u p)
  intro i
  cases i with
  | zero =>
    rw [strip,acts q hu hp]
    exact Or.inr (under c _)
  | succ i =>
    rw [strip,recovers q hu hp]
    have h : safe c (pred n c d) (ap (ap (ap p bot) (Raw.value (zero n c))) u) :=
      g 0 rfl (answers q) _ (closedVal _ Raw.valid Raw.valid) (start q) u hu a
    exact h i

theorem readSafe {m} (h : Pass M m) :
    safe c (pred n c d) (ap (ap m bot) (Raw.value (algebra n c))) :=
  h 0 rfl (answers q) _ (closedVal _ Raw.valid Raw.valid) (stable q)

end F17.Interaction
