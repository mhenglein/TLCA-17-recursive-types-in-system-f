import FrontierResearch.IteratorSection.Encoder

namespace F17.IteratorSection
open Pure.Model Diagonal
open Tags (ap absD eval absEq closedAp cb cp bot initial)
open CarrierAmplification (menu request closedRequest invoke program)
open LayerRecovery (term appLam appGen)
open FiniteSpecialisation.Relative (T)

def observe (π i k y) := ap (ap (ap (raw I π) y) (code i)) k
def view (π i k j) := absD (fun x => observe π i k (ap j x))

theorem runCore (u π b j p i) {k} (ck : Closed k) (cj : Closed j) (cp' : Closed p) :
    ap (ap (ap (raw I (core u π)) (request b j p)) (code i)) k =
    ap (ap (ap k (code b)) (view π i k j)) p := by
  have ct : Closed (tag u (coded (base I))) := closedTag _ (valid _)
  have cπ := closedRaw I π
  have h := closedRequest b j p
  have ci : Closed (code i) := cp _
  rw [raw,core,val,val]
  change ap (ap (ap (ap (ap (val general _ _) _) (raw I π)) _) _) _ = _
  rw [general,appGen _ _ _ ct,appLam _ _ _ _ cπ,appLam _ _ _ _ h,appGen _ _ _ ci,
    appLam _ _ _ _ ck,val,val,val]
  let ξ := push (code i) (push (tag u (coded (base I))) (coded (base I)))
  let ρ := push k (push (request b j p) (push (raw I π) Stream.Raw.empty))
  have cx : Valid ξ := ((valid _).pushD ct).pushD ci
  have cr : Valid ρ := ((Stream.Raw.valid.pushD cπ).pushD h).pushD ck
  change ap (ap (request b j p) (code i)) (val relay ξ ρ) = _
  rw [CarrierAmplification.run _ _ _ _ (closedVal _ cx cr),invoke,relay,
    appGen _ _ _ (show Closed (code b) from cp _),appLam _ _ _ _ cj,
    appLam _ _ _ _ cb,appLam _ _ _ _ cp']
  rfl

variable {u : Ty} {η π : Tm} {W : Policy} (s : Embeds 0 M u η π)

def image (u η π x) := ap (raw I (encoder u η π)) x
theorem imageClosed (u η π x) : Closed (image u η π x) := closedAp (closedRaw _ _) _

include s

theorem projectAt {x} (cx : Closed x) :
    ap (raw I π) (image u η π x) = ap (raw I (core u π)) x := by
  have h := sound (equation s (.var 0)) (valid (base I)) (Stream.Raw.valid.pushD cx)
  rw [val,val,val,val,term s.decode,term (encoderHas s),term (coreHas s)] at h
  exact h

theorem membership (a : menu W (encoder u η π) π) {x} (cx : Closed x) :
    holds W u initial (image u η π x) ↔ holds W M initial (ap (raw I (core u π)) x) := by
  constructor
  · intro v
    have z := program a (fun _ h => h.2.2.2) s.decode _ (imageClosed _ _ _ _) v
    rwa [projectAt s cx] at z
  intro v
  have l : Probes.limit η ≤ Probes.limit (encoder u η π) := Nat.le_max_left _ _
  have z := program a (fun _ h => Nat.lt_of_le_of_lt l h.2.2.1) s.code _
    (closedAp (closedRaw _ _) _) v
  have e := sound (compApply (a := T u) s.code.bound (coreHas s).bound (.var 0))
    (valid (base I)) (Stream.Raw.valid.pushD cx)
  change ap (val (encoder u η π) _ _) x = ap (val η _ _) (ap (val (core u π) _ _) x) at e
  rw [term s.code,term (coreHas s),term (encoderHas s)] at e
  unfold image
  rwa [e]

end F17.IteratorSection
