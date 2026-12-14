import FrontierResearch.PredicateChoices.Record

namespace F17.PredicateChoices
open Pure.Model Diagonal CarrierAmplification
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)
open Halving (pack packClosed)

def recorder (r z) := absD fun t => absD fun f => absD (record r z t f)
def payloadAt : Nat → D → D
  | 0, z => copy (prompt z)
  | n+1, z => recorder n z

theorem last (r z t f) : Tags.Fin (record r z t f) :=
  recordFin _ (constFin _) (constFin _) (constFin _) finId
theorem middle (r z t) : Tags.Fin (fun f => absD (record r z t f)) :=
  fun x u => recordFin r (constFin z) (constFin t) finId (constFin (hull (dom u))) x (cod u)
theorem outer (r z) : Tags.Fin (fun t => absD fun f => absD (record r z t f)) :=
  fun x u => recordFin r (constFin z) finId (constFin (hull (dom u)))
    (constFin (hull (dom (cod u)))) x (cod (cod u))

theorem recorderGood (r) {z} (a : Closed z) : Closed (recorder r z) :=
  closedAbs (outer _ _) fun _ b => closedAbs (middle _ _ _) fun _ c =>
    closedAbs (last _ _ _ _) fun _ d => good _ a b (packClosed c d)

theorem payloadGood (r) {z} (a : Closed z) : Closed (payloadAt r z) := by
  cases r
  · exact copyClosed (good _ a cb cb)
  exact recorderGood _ a

theorem payloadFin (r) {z} (a : Tags.Fin z) :
    Tags.Fin (fun x => payloadAt r (z x)) := by
  cases r with
  | zero => exact fun x u => promptFin a x (cod (cod u))
  | succ n =>
    exact fun x u => recordFin n a (constFin (hull (dom u))) (constFin (hull (dom (cod u))))
      (constFin (hull (dom (cod (cod u))))) x (cod (cod (cod u)))

theorem run (r z) {t f q} (u : Closed t) (v : Closed f) (w : Closed q) :
    ap (ap (ap (recorder r z) t) f) q = record r z t f q := by
  rw [recorder,eval (outer _ _) u,eval (middle _ _ _) v,eval (last _ _ _ _) w]

/-- A Boolean reader can be queried on the bottom argument,
giving one value which can be repeated as a quantified reader. -/
def replace (p : D) := copy (ap p bot)
def binary (z : D) := absD fun t => absD fun f =>
  absD fun p => record 0 z t f (replace p)

theorem replacement {p} (u : Tags.Fin p) : Tags.Fin (fun x => replace (p x)) :=
  fun x a => finAp u (constFin bot) x (cod (cod a))

theorem binaryLast (z t f) : Tags.Fin (fun p => record 0 z t f (replace p)) :=
  recordFin 0 (constFin _) (constFin _) (constFin _) (replacement finId)
theorem binaryMiddle (z t) : Tags.Fin (fun f => absD fun p => record 0 z t f (replace p)) :=
  fun x u => recordFin 0 (constFin z) (constFin t) finId
    (constFin (replace (hull (dom u)))) x (cod u)
theorem binaryOuter (z) :
    Tags.Fin (fun t => absD fun f => absD fun p => record 0 z t f (replace p)) :=
  fun x u => recordFin 0 (constFin z) finId (constFin (hull (dom u)))
    (constFin (replace (hull (dom (cod u))))) x (cod (cod u))

theorem binaryGood {z} (a : Closed z) : Closed (binary z) :=
  closedAbs (binaryOuter _) fun _ b => closedAbs (binaryMiddle _ _) fun _ c =>
    closedAbs (binaryLast _ _ _) fun _ d => good _ a b (packClosed c (copyClosed (closedAp d _)))

theorem runBinary (z) {t f p} (u : Closed t) (v : Closed f) (w : Closed p) :
    ap (ap (ap (binary z) t) f) p = record 0 z t f (replace p) := by
  rw [binary,eval (binaryOuter _) u,eval (binaryMiddle _ _) v,eval (binaryLast _ _ _) w]

end F17.PredicateChoices
