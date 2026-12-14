import FrontierResearch.CapturedIdentity.Observation

/-! The first application of the mask acts at Y. On re-entry the
corresponding site has type O. The captured operation still has
the very same threshold, independently of the current height. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)

open FiniteSpecialisation.Relative (a)

def initialChange (s m n) :=
  nextValue s n (alter (full m (n+1)) T (coded enc n) (n+1))
def received (s w n) := out s (mask w 2 Y (put (sample n)))
def later (w n) := out true (keep w 2 (put (sample n)))

theorem firstResponse (s m n) :
    response enc (dec s) n (alter (full m (n+1)) T (coded enc n) (n+1)) =
      flow (raw pack) (mask (full m (n+1)) 1 (algebra Y) (installed s n)) n := by
  let w := full m (n+1)
  have p : on w 0 (n+1) := by simp [w,ErasedArguments.on,full]
  have u : alter w T (coded enc n) (n+1) = mask w 0 (.all (.arr (algebra Y) a))
      (coded enc n) (n+1) := (keepHere p _).symm
  rw [u,responseAt _ _ (masked _ _ _ _),
    enterH _ _ _ (vc _ _) (litValid _) (viD _ _),keepHere p,
    encodeAt _ (by rfl) (masked _ _ _ _)]

theorem initial (s m n) (p : 1 ≤ m) : initialChange s m n = received s (full m (n+1)) n n := by
  rw [initialChange,atNext _ _ _ (firstResponse _ _ _)]
  exact once _ _ _ (by simp [ErasedArguments.on,full]; omega)

theorem initialZero (s n) : initialChange s 0 n = bot := by
  let w := full 0 (n+1)
  have q : ¬ on w 1 n := by simp [w,ErasedArguments.on,full]
  rw [initialChange,atNext _ _ _ (firstResponse _ _ _),
    enter _ _ _ (viD _ _) vz (incomingValid _) vz vz,keep,if_neg q]

theorem secondStep (w n) (p : on w 2 (n+1)) (u : on w 5 n) :
    nextValue true n (received true w (n+1) (n+1)) = later w n n := by
  apply Eq.trans _ (CapturedIdentity.twice n w u)
  apply atNext
  rw [received,responseAt _ _ (outValid _ _),capture (masked _ _ _ _) (litValid _) (viD _ _),
    firstMask _ (sampleValid _),secondMask _ (sampleValid _),
    keepAct,keepAct,keepHere p]
  change act (act (mask w 4 (.all (.arr (algebra O) a)) (sample (n+1))) _) (retained w n)
    (n+1) = _
  rw [enterH _ _ _ (sampleValid _) (litValid _) (retainedValid _ _),
    keepHere (above p (by decide : 2 ≤ 4)),encodeAt _ (sampleEq _) (masked _ _ _ _)]

theorem nextStep (w n) (p : on w 2 (n+1)) :
    nextValue true n (later w (n+1) (n+1)) = later w n n := by
  apply Eq.trans _ (again n w)
  apply atNext
  rw [later,responseAt _ _ (outValid _ _),capture (keepValid (putValid _) _ _) (litValid _) (viD _ _),
    firstCut _ (sampleValid _),secondCut _ (sampleValid _),
    keepAct,keepAct,keepHere p]
  exact encodeAt _ (sampleEq _) (retainedValid _ _)

theorem extinguish (w n) (p : ¬ on w 2 n) : later w n n = bot := by
  apply applyExt _ (outValid _ _) vz
  intro t u
  apply applyExt _ (actValid (outValid _ _) _) (actValid vz _)
  intro k v
  rw [capture (keepValid (putValid _) _ _) u v,firstCut _ (sampleValid _),
    keepAct,keepAct,keep,if_neg p,applyZero,applyZero]
  rfl

theorem dies (w n) (p : ¬ on w 2 0) : finish true n (later w n n) = bot := by
  induction n with
  | zero => rw [extinguish _ _ p,bottomEnd]
  | succ n h =>
    by_cases active : on w 2 (n+1)
    · rw [step,nextStep _ _ active,h]
    rw [extinguish _ _ active,bottomEnd]

end F17.CapturedIdentity
