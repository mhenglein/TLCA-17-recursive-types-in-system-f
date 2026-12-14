import FrontierResearch.ReplacementValues.Pad

/-! The replacement makes the stored function an actual identity.
This defeats its ability to keep passing the same cutoff back. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)
open CapturedIdentity
open FiniteSpecialisation.Relative (a b)


theorem idFlow {k} (c : valid k) : flow (raw CapturedIdentity.ident) k = k := by
  apply extR (vFlow (validRaw _) c) c
  intro X cx
  apply extR (actValid (vFlow (validRaw _) c) _) (actValid c _)
  intro j cj
  apply extR (actValid (actValid (vFlow (validRaw _) c) _) _) (actValid (actValid c _) _)
  intro r cr
  apply extR (actValid (actValid (actValid (vFlow (validRaw _) c) _) _) _)
    (actValid (actValid (actValid c _) _) _)
  intro p cp
  have e : compose (raw CapturedIdentity.ident) j = j := by
    apply extR (vCompose (validRaw _) cj) cj
    intro x cx
    rw [CapturedIdentity.comp _ _ cx,idAt (actValid cj _)]
  change invoke _ _ _ _ _ = _
  rw [flowAt _ _ cx cj cr cp,e]
  rfl

theorem plainBoth (s w n) :
    out s (bundle w n) = received false w n := by
  rw [received,plain (masked _ _ _ _),firstMask _ (sampleValid _)]
  cases s with
  | false => rw [plain (bundleValid _ _),leftPart]
  | true =>
    apply extR (outValid _ _) (keepValid (masked _ _ _ _) _ _)
    intro t ct
    apply extR (actValid (outValid _ _) _) (actValid (keepValid (masked _ _ _ _) _ _) _)
    intro k ck
    rw [capture (bundleValid _ _) ct ck,leftPart,rightPart,idFlow ck]

theorem changeH (R w r u) {x X k} (v : valid X) (c : valid k) {i}
    (h : ErasedArguments.on w r i) :
    act (act (change R w (.all (.arr (algebra u) a)) r x) X) k i =
      act (act x X) (change R w (algebra u) (r+1) k) i := by
  change feed (i+1) (feed (i+1) (trans R w (.all (.arr (algebra u) a)) r i (x i)) X) k = _
  rw [applyAll _ _ v _ _ _ _ h,applyArr _ _ c _ _ _ _ _ h,a,trans,if_pos h]
  rfl

theorem sendNew (R s n w r u) (h : ErasedArguments.on w r n) :
    invoke (change R w (algebra u) r (installed s n)) zero (incoming n) zero zero n =
      out s (act (change R w (.arr a u) (r+1) (incoming n)) zero) n := by
  change run n (trans R w (algebra u) r n (installed s n n)) zero (incoming n) zero zero = _
  rw [run,algebra,applyAll _ _ vz _ _ _ _ h,
    applyArr _ _ (incomingValid n) _ _ _ _ _ h,
    applyArr _ _ vz _ _ _ _ _ h,applyArr _ _ vz _ _ _ _ _ h,
    b,trans,if_pos h]
  exact installedAt _ _ vz (goodChange _ _ _ _ (incomingValid _))
    (goodChange _ _ _ _ vz) (goodChange _ _ _ _ vz)

theorem firstAt (R s m n) (p : 1 ≤ m) :
    nextValue s n (change R (full m (n+1)) T 0 (coded enc n) (n+1)) =
      out s (act (change R (full m (n+1)) fieldType 2 (incoming n)) zero) n := by
  let w := full m (n+1)
  have u : ErasedArguments.on w 0 (n+1) := by simp [ErasedArguments.on,w,full]
  have l : ErasedArguments.on w 1 n := by simp [ErasedArguments.on,w,full]; omega
  apply Eq.trans _ (sendNew R s n w _ Y l)
  apply atNext
  change response _ _ _ (change _ _ (.all (.arr (algebra Y) a)) _ _ _) = _
  rw [responseAt _ _ (goodChange _ _ _ _ (vc _ _)),
    changeH _ _ _ _ (litValid _) (viD _ _) u,
    encodeAt _ (by rfl) (goodChange _ _ _ _ (viD _ _))]

def alteredTop (m n) := change pad (full m (n+1)) T 0 (coded enc n) (n+1)

theorem nextNew (s m n) (p : 1 ≤ m) :
    nextValue s n (alteredTop m n) = received false (full m (n+1)) n n := by
  rw [alteredTop,firstAt _ _ _ _ p,suppliedMap,plainBoth]

end F17.ReplacementValues
