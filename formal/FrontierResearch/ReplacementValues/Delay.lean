import FrontierResearch.ReplacementValues.Restore

/-! The shallow replacement leaves a second capture at depth six.
The resulting value is exactly C114's later value at triple width. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)
open CapturedIdentity
open FiniteSpecialisation.Relative (a b)


def wider (w : Window) : Window := ⟨w.span*3,w.root,w.offset⟩

theorem six (w x) : keep w 6 x = keep (wider w) 2 x := by
  funext i
  simp only [keep,wider,ErasedArguments.on,Nat.mul_assoc]

theorem repeatAt (w n) (p : on w 5 n) :
    invoke (mask w 5 (algebra O) (installed true n)) zero (incoming n) zero zero n =
      later (wider w) n n := by
  rw [enter _ _ _ (viD _ _) vz (incomingValid _) vz vz,keepHere p,
    installedAt _ _ vz (masked _ _ _ _) (masked _ _ _ _) (masked _ _ _ _),
    maskArr _ _ _ _ (incomingValid _) vz,incomingAt _ (masked _ _ _ _),
    maskO _ _ (putValid _),six]
  rfl

theorem deeper (w n) (p : on w 2 (n+1)) (u : on w 5 n) :
    nextValue true n (received false w (n+1) (n+1)) = later (wider w) n n := by
  apply Eq.trans _ (repeatAt w n u)
  apply atNext
  rw [received,responseAt _ _ (outValid _ _),plain (masked _ _ _ _),
    firstMask _ (sampleValid _),keepAct,keepAct,keepHere p]
  change act (act (mask w 4 (.all (.arr (algebra O) a)) (sample (n+1))) _) _ (n+1) = _
  rw [enterH _ _ _ (sampleValid _) (litValid _) (viD _ _),
    keepHere (above p (by decide : 2 ≤ 4)),encodeAt _ (sampleEq _) (masked _ _ _ _)]

def observe (R : Rule) (s m n) :=
  remaining T enc (dec s) n (recover (dec s) n (replaceTop R m (n+1) T (coded enc n)))

theorem delay (m n) (p : 1 ≤ m) :
    observe pad true m n = if m*6 < n+1 then bot else Tags.codes.get 1 := by
  change finish true n (nextValue true n (alteredTop m n)) = _
  rw [nextNew _ _ _ p]
  cases n with
  | zero =>
    rw [if_neg (by omega)]
    exact atZero false (full m 1) (by simp [ErasedArguments.on,full]; omega)
  | succ n =>
    rw [CapturedIdentity.step,deeper _ _ (by simp [ErasedArguments.on,full];omega)
      (by simp [ErasedArguments.on,full];omega)]
    split
    · apply dies; simp [ErasedArguments.on,wider,full];omega
    apply survives; simp [ErasedArguments.on,wider,full];omega

end F17.ReplacementValues
