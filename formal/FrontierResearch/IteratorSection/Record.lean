import FrontierResearch.IteratorSection.Core

/-! One recording iterator can test the two nested requests.
The answer predicate forbids a set of child records and one parent. -/
namespace F17.IteratorSection
open Pure.Model Diagonal
open Tags (ap absD eval absEq closedAp closedAbs cb cp bot initial constFin finAp)
open Tags.Boundary (finId)
open CarrierAmplification (request closedRequest echo echoClosed copy copyClosed judge inner innerFin)
open LayerRecovery (term)

def record (t f p : D) := ExactStep.record t f bot p
def step := absD (fun t => absD (fun f => absD (record t f)))

theorem support {t f p} (a : Tags.Fin t) (b : Tags.Fin f) (c : Tags.Fin p) :
    Tags.Fin (fun x => record (t x) (f x) (p x)) :=
  ExactStep.finite a b (constFin _) c

theorem first : Tags.Fin (fun t => absD (fun f => absD (record t f))) :=
  fun x a => support finId (constFin _) (constFin _) x (cod (cod a))
theorem second (t) : Tags.Fin (fun f => absD (record t f)) :=
  fun x a => support (constFin t) finId (constFin _) x (cod a)
theorem third (t f) : Tags.Fin (record t f) :=
  support (constFin t) (constFin f) finId

theorem stepClosed : Closed step :=
  closedAbs first fun _ ct => closedAbs (second _) fun _ cf =>
    closedAbs (third _ _) fun _ c =>
      Halving.packClosed (Halving.packClosed ct cf) (Halving.packClosed cb c)

theorem run {t f p} (ct : Closed t) (cf : Closed f) (c : Closed p) :
    ap (ap (ap step t) f) p = record t f p := by
  rw [step,eval first ct,eval (second _) cf,eval (third _ _) c]

theorem fields {b c f g p q} (e : record (code b) f p = record (code c) g q) :
    b = c ∧ f = g ∧ p = q := by
  obtain ⟨h,v,_,w⟩ := ExactStep.fields e
  exact ⟨(hit _ _).mp (h.symm ▸ (show code c (key c) from Ent.refl)),v,w⟩

theorem viewClosed (π i k j) : Closed (view π i k j) := by
  have v : Tags.Fin (fun x => observe π i k (ap j x)) :=
    finAp (finAp (finAp (constFin _) (finAp (constFin _) finId)) (constFin _)) (constFin _)
  exact closedAbs v fun _ _ => closedAp (closedAp (closedAp (closedRaw _ _) _) _) _

theorem viewAt (π i k j) {x} (c : Closed x) :
    ap (view π i k j) x = observe π i k (ap j x) :=
  eval (finAp (finAp (finAp (constFin _) (finAp (constFin _) finId)) (constFin _)) (constFin _)) c

variable {u : Ty} {η π : Tm} (s : Embeds 0 M u η π)
include s

theorem inverse {x} (cx : Closed x) : ap (raw I π) (ap (raw I η) x) = x := by
  have e := sound s.left (valid (base I)) (Stream.Raw.valid.pushD cx)
  rw [val,val,val,term s.decode,term s.code] at e
  exact e

theorem strict : ap (raw I π) bot = bot := by
  funext t
  apply propext
  refine ⟨fun v => ?_,fun w => False.elim w⟩
  have f : Tags.Fin (ap (raw I π)) := finAp (constFin _) finId
  have h := f.mono (y := ap (raw I η) bot) (fun _ z => False.elim z) v
  rwa [inverse s cb] at h

theorem silent (i k) : view π i k bot = bot := by
  apply Eq.trans _ (Tags.eta cb)
  apply absEq
  intro x _
  rw [observe,Tags.apBot,strict s,Tags.apBot,Tags.apBot]

theorem child (c) {x} (cx : Closed x) :
    ap (view π vv step (judge (encoder u η π) c)) x = record (code c) bot (copy x) := by
  rw [viewAt _ _ _ _ cx,judge,eval (innerFin _ _) cx]
  change ap (ap (ap (raw I π) (image u η π (request c bot (copy x)))) (code vv)) step = _
  rw [projectAt s (closedRequest _ _ _),runCore _ _ _ _ _ _ stepClosed cb (copyClosed cx),
    silent s,run (show Closed (code c) from cp _) cb (copyClosed cx)]

end F17.IteratorSection
