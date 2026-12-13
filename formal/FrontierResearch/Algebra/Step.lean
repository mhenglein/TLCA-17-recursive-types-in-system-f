import FrontierResearch.Algebra.Observe

namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)

/-- Ignore the abstract carrier tag and the recursive call.
The argument p is probed at the fixed tag i and value b. -/
def finish (i : Nat) (k b up p : D) := ap k (ap up (obs p i b))
def mid (i : Nat) (k b up : D) := absD (fun _ => absD (finish i k b up))
def step (i : Nat) (k b : D) := absD (fun _ => absD (mid i k b))

theorem lastFin (i k b up) : Tags.Fin (finish i k b up) :=
  finAp (constFin _) (finAp (constFin _) (finAp (cf _) (constFin _)))
theorem midFin (i k b) : Tags.Fin (mid i k b) :=
  fun x a => finAp (constFin k) (cf (obs (hull (dom (cod a))) i b)) x (cod (cod a))
theorem stepGood (i b) {k} (hk : Closed k) : Closed (step i k b) :=
  closedAbs (constFin _) (fun _ _ =>
    closedAbs (midFin i k b) (fun up _ =>
      closedAbs (constFin _) (fun _ _ =>
        closedAbs (lastFin i k b up) (fun _ _ => closedAp hk _))))

theorem runStep (i k b) {X up rec p} (x : Closed X) (u : Closed up)
    (r : Closed rec) (g : Closed p) :
    ap (ap (ap (ap (step i k b) X) up) rec) p = ap k (ap up (obs p i b)) := by
  rw [step,eval (constFin _) x,eval (midFin _ _ _) u,mid,
    eval (constFin _) r,eval (lastFin _ _ _ _) g]; rfl

def steps (i : Nat) (k b : Row) : Row := fun j => step i (k j) (b j)

/-- The chosen step respects every abstract carrier in the table.
The result variable receives q. -/
theorem related {l i} (ok : TableOK l) (a : three i) {b : Row} (gb : good b)
    {k t q} (h : test (table l) t start q k) :
    holds (table l) (RAlg (t.liftAt 0) (.var 0)) (extendAt 0 q start) (steps i k b) := by
  intro j c w up gu u rec gr _ p gp r
  have e : act (act (act (act (steps i k b) (diag (codes.get j))) up) rec) p =
      act k (act up (atTag p i b)) := funext fun v =>
    runStep _ _ _ (codes.valid _) (gu v) (gr v) (gp v)
  rw [e]
  apply h _ (actGood gu _)
  have testAt := r i total ⟨a,ok.top⟩ b gb trivial
  have hx : c.holds (atTag p i b) := testAt
  have ans := u _ (actGood (actGood gp _) _) hx
  rw [weaken,weaken] at ans
  exact ans

end F17.Algebra
