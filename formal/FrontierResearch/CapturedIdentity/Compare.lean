import FrontierResearch.CapturedIdentity.Relay

/-! The exact boundary is twice the width for the decoder that
uses the stored identity. The other decoder always succeeds for
positive widths. The existing C113 experiment is unchanged. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)

open FiniteSpecialisation.Relative (a)

theorem ordinary (w n) (p : on w 5 n) :
    invoke (mask w 5 (algebra O) (installed false n)) zero (incoming n) zero zero n =
      value T enc n := by
  rw [enter _ _ _ (viD _ _) vz (incomingValid _) vz vz,keepHere p,
    installedAt _ _ vz (masked _ _ _ _) (masked _ _ _ _) (masked _ _ _ _),
    maskArr _ _ _ _ (incomingValid _) vz,incomingAt _ (masked _ _ _ _),
    maskO _ _ (putValid _),plain (keepValid (putValid _) _ _),
    first,keepAct,keepAct,take _ _ (sampleValid _) vz (validRaw _),
    fstAt (sampleValid _) (validRaw _),keepHere (above p (by decide : 5 ≤ 6)),sampleEq]

theorem discarded (w n) (p : on w 2 (n+1)) (u : on w 5 n) :
    nextValue false n (received false w (n+1) (n+1)) = value T enc n := by
  apply Eq.trans _ (ordinary w n u)
  apply atNext
  rw [received,responseAt _ _ (outValid _ _),plain (masked _ _ _ _),
    firstMask _ (sampleValid _),keepAct,keepAct,keepHere p]
  change act (act (mask w 4 (.all (.arr (algebra O) a)) (sample (n+1))) _) _ (n+1) = _
  rw [enterH _ _ _ (sampleValid _) (litValid _) (viD _ _),
    keepHere (above p (by decide : 2 ≤ 4)),encodeAt _ (sampleEq _) (masked _ _ _ _)]

theorem firstSample (w) (p : on w 2 0) :
    first (mask w 2 Y (put (sample 0))) 0 = start T := by
  rw [firstMask _ (sampleValid _),keepHere p,mask,keepHere (above p (by decide : 2 ≤ 4)),
    localId (readyArgs w) clean (argsGood _) _ _ (sampleValid _) (Nat.zero_le _),sampleEq]
  rfl

theorem giveStart (x : Row) (h : x 0 = start T) {k} (c : valid k) :
    act (act x (lit 0)) k 0 = codes.get 1 := by
  simp only [act,h]
  change feed 1 (feed 1 (gate (const 0 (codes.get 1))) (lit 0)) k = _
  rw [gateOn _ (litValid _) (fun _ _ => rfl)]
  exact constAt 0 _ c

theorem atZero (s w) (p : on w 2 0) :
    finish s 0 (received s w 0 0) = codes.get 1 := by
  change act (act (received s w 0) (lit 0)) zero 0 = _
  cases s with
  | false => rw [received,plain (masked _ _ _ _),giveStart _ (firstSample w p) vz]
  | true => rw [received,capture (masked _ _ _ _) (litValid _) vz,
      secondMask _ (sampleValid _),giveStart _ (firstSample w p) (vFlow (cutValid _) vz)]

theorem survives (w n) (p : on w 2 0) :
    finish true n (later w n n) = codes.get 1 := by
  induction n with
  | zero =>
    change act (act (later w 0) (lit 0)) zero 0 = _
    rw [later,capture (keepValid (putValid _) _ _) (litValid _) vz]
    apply giveStart _ _ (vFlow (actValid (actValid (keepValid (putValid _) _ _) _) _) vz)
    rw [firstCut _ (sampleValid _),keepHere p,sampleEq];rfl
  | succ n h =>
    have u : on w 2 (n+1) := by unfold ErasedArguments.on at *; omega
    rw [step,nextStep _ _ u,h]

def trial (s m n) := checkAt T enc (dec s) (n+1)
  (alter (full m (n+1)) T (coded enc n) (n+1))

theorem evaluate (s m n) : trial s m n = finish s n (initialChange s m n) := rfl

theorem control (m n) (p : 1 ≤ m) : trial false m n = codes.get 1 := by
  rw [evaluate,initial _ _ _ p]
  cases n with
  | zero => exact atZero _ _ (by simp [ErasedArguments.on,full]; omega)
  | succ n =>
    rw [step,discarded,noChange] <;> simp [ErasedArguments.on,full] <;> omega

theorem exactCut (m n) :
    trial true m n = if m * 2 < n+1 then bot else codes.get 1 := by
  rw [evaluate]
  by_cases p : 1 ≤ m
  · rw [initial _ _ _ p]
    cases n with
    | zero =>
      rw [if_neg (by omega)]
      exact atZero _ _ (by simp [ErasedArguments.on,full]; omega)
    | succ n =>
      rw [step,secondStep _ _ (by simp [ErasedArguments.on,full]; omega)
        (by simp [ErasedArguments.on,full]; omega)]
      split
      · apply dies; simp [ErasedArguments.on,full]; omega
      apply survives; simp [ErasedArguments.on,full]; omega
  have eq : m = 0 := by omega
  subst m
  rw [initialZero,bottomEnd,if_pos (by omega)]

end F17.CapturedIdentity
