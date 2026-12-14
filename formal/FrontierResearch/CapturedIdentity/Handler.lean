import FrontierResearch.CapturedIdentity.Projections

/-! The decoder handler and the observation applied to it. The
first map returns precisely the original encoded top at n. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)

open FiniteSpecialisation.Relative (a b)

def algebra (u : Ty) := Ty.all (.arr (.arr a u) (.arr (.arr a b) (.arr (P a) b)))

def installed (s n) := flow (raw (unpack s)) (fixedK n)
def incoming (n) := compose (raw pack) (fixedJ T enc n)
def sample (n) := fill zero n (value T enc n)

theorem viD (s n) : valid (installed s n) := vFlow (validRaw _) (vk _)
theorem incomingValid (n) : valid (incoming n) := vCompose (validRaw _) (vj _ _ _)
theorem sampleValid (n) : valid (sample n) := fillValid vz _ (valueClosed _ _ _)
theorem putValid (x) : valid (put x) := actValid (validRaw _) _
theorem outValid (s x) : valid (out s x) := actValid (validRaw _) _
theorem cutValid (w) : valid (idCut w) := keepValid (validRaw _) _ _

theorem incomingAt (n) {x} (v : valid x) :
    act (incoming n) x = put (sample n) := by
  rw [incoming,comp _ _ v]
  have eq : act (fixedJ T enc n) x = sample n := by
    funext i
    unfold act fixedJ sample fill
    split
    · subst i; rw [constAt _ _ v]
    exact feedBot _ _
  rw [eq]; rfl

theorem installedAt (s n) {X j r p} (c : valid X) (v : valid j) (u : valid r) (z : valid p) :
    invoke (installed s n) X j r p n = out s (act j zero) n := by
  rw [installed,flowAt _ _ c v u z]
  change run n (fixedK n n) X _ r p = _
  rw [show fixedK n n = handler n by simp [fixedK,fill],
    action _ c (vCompose (validRaw _) v) u z]
  change act (compose _ j) zero n = _
  rw [comp _ _ vz]; rfl

theorem enter (w r u) {k X j f p} (ck : valid k) (c : valid X) (v : valid j)
    (cf : valid f) (cp : valid p) :
    invoke (mask w r (algebra u) k) X j f p =
      keep w r (invoke k X (mask w (r+1) (.arr a u) j)
        (mask w (r+1) (.arr a b) f) (mask w (r+1) (P a) p)) := by
  rw [invoke,algebra,maskAll _ _ _ ck c,maskArr _ _ _ _ (actValid ck _) v,
    maskArr _ _ _ _ (actValid (actValid ck _) _) cf,
    maskArr _ _ _ _ (actValid (actValid (actValid ck _) _) _) cp]
  exact maskV _ _ _ (actValid (actValid (actValid (actValid ck _) _) _) _)

theorem enterH (w r u) {y X k} (cy : valid y) (c : valid X) (v : valid k) :
    act (act (mask w r (.all (.arr (algebra u) a)) y) X) k =
      keep w r (act (act y X) (mask w (r+1) (algebra u) k)) := by
  rw [maskAll _ _ _ cy c,maskArr _ _ _ _ (actValid cy _) v]
  exact maskV _ _ _ (actValid (actValid cy _) _)

theorem once (s n w) (p : on w 1 n) :
    invoke (mask w 1 (algebra Y) (installed s n)) zero (incoming n) zero zero n =
      out s (mask w 2 Y (put (sample n))) n := by
  rw [enter _ _ _ (viD s n) vz (incomingValid _) vz vz,keepHere p,
    installedAt _ _ vz (masked _ _ _ _) (masked _ _ _ _) (masked _ _ _ _),
    maskArr _ _ _ _ (incomingValid _) vz,incomingAt _ (masked _ _ _ _)]

def retained (w n) := flow (idCut w) (installed true n)
theorem retainedValid (w n) : valid (retained w n) :=
  vFlow (cutValid _) (viD _ _)

theorem twice (n w) (p : on w 5 n) :
    invoke (mask w 5 (algebra O) (retained w n)) zero (incoming n) zero zero n =
      out true (keep w 2 (put (sample n))) n := by
  rw [enter _ _ _ (retainedValid _ _) vz (incomingValid _) vz vz,keepHere p,
    retained,flowAt _ _ vz (masked _ _ _ _) (masked _ _ _ _) (masked _ _ _ _),
    installedAt _ _ vz (vCompose (cutValid _) (masked _ _ _ _))
      (masked _ _ _ _) (masked _ _ _ _),comp _ _ vz,
    cutActs _ (actValid (masked _ _ _ _) _),maskArr _ _ _ _ (incomingValid _) vz,
    incomingAt _ (masked _ _ _ _),maskO _ _ (putValid _),keepKeep _ _ _ _ (by decide)]

theorem again (n w) :
    invoke (retained w n) zero (incoming n) zero zero n =
      out true (keep w 2 (put (sample n))) n := by
  rw [retained,flowAt _ _ vz (incomingValid _) vz vz,
    installedAt _ _ vz (vCompose (cutValid _) (incomingValid _)) vz vz,
    comp _ _ vz,incomingAt _ vz,cutActs _ (putValid _)]

end F17.CapturedIdentity
