import FrontierResearch.Algebra.Law

namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (program okRun)

/-- Test the result at tag zero using the relation at the last
variable. The carrier relation itself need not be available there. -/
theorem reflect {W r t c} (w : Tests W) (hr : Passes W (RType t) r) (law : Law t c r) :
    Reflects W t c := by
  intro x gx rel
  rw [pair w]
  intro i a b gb
  have g : good (atTag x i b) := actGood (actGood gx _) _
  apply observe w (fun _ => w.low) g
  intro q m k gk f
  let y := act (program c x) x
  have gy : good y := fun j => closedAp (okRun c _ (gx j)) _
  have rq := hr x gx 0 q m
  have gs : good (steps i k b) := fun j => stepGood _ _ (gk j)
  have ret := rq _ gs (related w a gb f) y gy (by rw [weaken]; exact rel)
  have e : act (act (act (program r x) (diag (codes.get 0))) (steps i k b)) y =
      act k (atTag x i b) :=
    funext fun j => lawValue law i _ _ (gx j) (gk j)
  rw [← e]
  exact ret

theorem exclude {n c t r us} (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (u : uses us 0 c) (p : uses us 0 r) (law : Law t c r) : False :=
  noCode (tableTests (ok us)) (readyType (ok us) t (fun _ => readyLeast))
    (runTyped hc u) (reflect (tableTests (ok us)) (runTyped hr p) law)

end F17.Algebra
