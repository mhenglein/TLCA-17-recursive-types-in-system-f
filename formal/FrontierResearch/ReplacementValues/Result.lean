import FrontierResearch.ReplacementValues.Pair

/-! Both C114 decoders give the original answer at every positive
width under one admissible intervention. A split at the same type
would have to lose the result for that intervention too. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)
open CapturedIdentity
open FiniteSpecialisation.Relative (a b)


theorem withoutEffect (s) {x} (v : valid x) (e : second x = raw CapturedIdentity.ident) :
    out s x = CapturedIdentity.first x := by
  cases s with
  | false => exact plain v
  | true =>
    have c : valid (CapturedIdentity.first x) := actValid (actValid v _) _
    apply extR (outValid _ _) c
    intro t ct
    apply extR (actValid (outValid _ _) _) (actValid c _)
    intro k ck
    rw [capture v ct ck,e,idFlow ck]

theorem original (s n) : out s (put (sample n)) n = value T enc n := by
  have e : second (put (sample n)) = raw CapturedIdentity.ident := by
    rw [second,take _ _ (sampleValid _) vz (validRaw _),sndAt (sampleValid _) (validRaw _)]
  rw [withoutEffect s (putValid _) e,CapturedIdentity.first,
    take _ _ (sampleValid _) vz (validRaw _),fstAt (sampleValid _) (validRaw _),sampleEq]

theorem secondAt (s n w) (u : on w 2 (n+1)) (h : on w 5 n) :
    nextValue s n (change patch w B 4 (sample (n+1)) (n+1)) = value T enc n := by
  have eq := sendNew patch s n w 5 O h
  rw [show Ty.arr a O = toO from rfl,show 5+1 = 6 from rfl,freshMap,original] at eq
  apply Eq.trans _ eq
  apply atNext
  change response _ _ _ (change _ _ (.all (.arr (algebra O) a)) _ _ _) = _
  rw [responseAt _ _ (goodChange _ _ _ _ (sampleValid _)),
    changeH _ _ _ _ (litValid _) (viD _ _) (above u (by decide)),
    encodeAt _ (sampleEq _) (goodChange _ _ _ _ (viD _ _))]

theorem repaired (s m n) (p : 1 ≤ m) : observe patch s m n = Tags.codes.get 1 := by
  let w := full m (n+1)
  have h : on w 2 n := by simp [w,ErasedArguments.on,full];omega
  change finish s n (nextValue s n (change patch w T 0 (coded enc n) (n+1))) = _
  have e := firstAt patch s m n p
  change _ = out s (delivered w n) n at e
  rw [e,withoutEffect _ (deliveredValid _ _) (secondGot _ _),firstGot _ _ _ h]
  cases n with
  | zero =>
    rw [change,interval _ _ _ _ _ (sampleValid _ _) (above h (by decide)) (Nat.zero_le _),
      sampleEq,noChange]
  | succ n =>
    rw [CapturedIdentity.step,secondAt _ _ _ h (by simp [w,ErasedArguments.on,full];omega),noChange]

theorem dropped (s n) : observe patch s 0 n = bot := by
  let w := full 0 (n+1)
  have u : ErasedArguments.on w 0 (n+1) := by simp [ErasedArguments.on,w,full]
  have l : ¬ ErasedArguments.on w 1 n := by simp [ErasedArguments.on,w,full]
  change finish s n (nextValue s n (change patch w T 0 (coded enc n) (n+1))) = _
  have e : nextValue s n (change patch w T 0 (coded enc n) (n+1)) = bot := by
    let k := change patch w (algebra Y) 1 (installed s n)
    have eq : k n = bot := by
      rw [show k n = trans patch w (algebra Y) 1 n (installed s n n) from rfl,dormant _ _ _ _ _ _ l]
      simp [patch,pad]
    have z : invoke k zero (incoming n) zero zero n = bot := by
      change run n (k n) zero (incoming n) zero zero = _
      simp only [run,eq,feedBot]
    apply Eq.trans _ z
    apply atNext
    change response _ _ _ (change _ _ (.all (.arr (algebra Y) a)) _ _ _) = _
    rw [responseAt _ _ (goodChange _ _ _ _ (vc _ _)),
      changeH _ _ _ _ (litValid _) (viD _ _) u,encodeAt _ (by rfl) (goodChange _ _ _ _ (viD _ _))]
  rw [e,bottomEnd]

end F17.ReplacementValues
