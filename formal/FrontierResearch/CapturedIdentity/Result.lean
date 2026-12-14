import FrontierResearch.CapturedIdentity.Compare

/-! Compare the very same actual-decoder expressions as C113. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)


def before (s n) := remaining T enc (dec s) n (recover (dec s) n (coded enc n))
def changed (s m n) := remaining T enc (dec s) n
  (recover (dec s) n (alter (full m (n+1)) T (coded enc n)))

theorem beforeValue (s n) : before s n = codes.get 1 := by
  have h : fill (coded enc n) (n+1) (value T enc (n+1)) = coded enc n := by
    funext i
    unfold fill; split
    · subst i; rfl
    rfl
  have r := noChange s (n+1)
  rw [step,nextValue,response,h] at r
  exact r

theorem actualTrial (s m n) : trial s m n = changed s m n :=
  actual _ _ _ _ _

theorem both (m n) :
    (∀ s, before s n = codes.get 1) ∧
    changed true m n = (if m*2 < n+1 then bot else codes.get 1) ∧
    changed false m n = (if m = 0 then bot else codes.get 1) := by
  rw [← actualTrial,← actualTrial,exactCut]
  refine ⟨fun s => beforeValue s n,rfl,?_⟩
  split
  · subst m; rw [evaluate,initialZero,bottomEnd]
  exact CapturedIdentity.control m n (by omega)

theorem size : depth T = 7 := rfl

theorem inRange (m n) (l : m * depth T < n+1) :
    before true n ≠ changed true m n ∧ changed true m n = bot := by
  have u : 2 ≤ depth T := by decide
  have a := (both m n).2.1
  rw [if_pos (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m u) l)] at a
  rw [beforeValue,a]
  exact ⟨SwappedModels.nonzero,rfl⟩

end F17.CapturedIdentity
