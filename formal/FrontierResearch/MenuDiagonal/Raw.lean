import FrontierResearch.MenuDiagonal.Controls

/-! A semantic control in the same graph algebra.
There is no System F typing argument for these operations. -/
namespace F17.MenuDiagonal.Raw
open Pure.Model Diagonal
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval initial)
open Tags.Boundary (finId)
open Joins (identity ci)

def put (p : D) := absD fun s => ap (ap s s) p
def C := absD put
def pick := absD fun _ => identity
def call (s : D) := absD fun x => ap x s
def decoder := call pick

def invoke (i : Ty) (g s p : D) := ap (ap (ap (ap g (code i)) identity) (call s)) p
def handler (i g) := absD fun s => absD (invoke i g s)
def fold (i g) := call (handler i g)
def R (i) := absD fun _ => absD (fold i)

theorem putFin (p) : Tags.Fin (fun s => ap (ap s s) p) :=
  finAp (finAp finId finId) (constFin _)
theorem cf : Tags.Fin put :=
  fun x a => finAp (constFin (ap (hull (dom a)) (hull (dom a)))) finId x (cod a)
theorem cc : Closed C :=
  closedAbs cf fun _ _ => closedAbs (putFin _) fun _ h => closedAp (closedAp h _) _
theorem make {p} (a : Closed p) : ap C p = put p := eval cf a

theorem callGood (s) : Closed (call s) :=
  closedAbs (finAp finId (constFin _)) fun _ h => closedAp h _
theorem called (s) {x} (u : Closed x) : ap (call s) x = ap x s :=
  eval (finAp finId (constFin _)) u

theorem read {p} (u : Closed p) : ap decoder (ap C p) = p := by
  have k : Closed pick := closedAbs (constFin _) fun _ _ => ci
  have e : ap pick pick = identity := eval (constFin _) k
  rw [decoder,called pick (closedAp cc _),make u,put,eval (putFin _) k,e,
    identity,eval finId u]

theorem finite (i) {g s p} (u : Tags.Fin g) (v : Tags.Fin s) (w : Tags.Fin p) :
    Tags.Fin (fun x => invoke i (g x) (s x) (p x)) := by
  apply finAp _ w
  apply finAp (finAp (finAp u (constFin _)) (constFin _))
  exact fun x a => finAp (constFin (hull (dom a))) v x (cod a)

theorem inner (i g) : Tags.Fin (fun s => absD (invoke i g s)) :=
  fun x a => finite i (constFin g) finId (constFin (hull (dom a))) x (cod a)
theorem last (i g s) : Tags.Fin (invoke i g s) :=
  finite i (constFin _) (constFin _) finId
theorem outer (i) : Tags.Fin (handler i) :=
  fun x a => finite i finId (constFin (hull (dom a))) (constFin (hull (dom (cod a))))
    x (cod (cod a))
theorem handlerGood (i) {g} (u : Closed g) : Closed (handler i g) :=
  closedAbs (inner i g) fun s _ => closedAbs (last i g s) fun _ _ =>
    closedAp (closedAp (closedAp (closedAp u _) _) _) _
theorem atFold (i) : Tags.Fin (fold i) :=
  fun x t => finAp (constFin (hull (dom t))) (outer i) x (cod t)
theorem rc (i) : Closed (R i) :=
  closedAbs (constFin _) fun _ _ => closedAbs (atFold _) fun _ _ => callGood _
theorem result (i) {y g} (v : Closed y) (u : Closed g) : ap (ap (R i) y) g = fold i g := by
  rw [R,eval (constFin _) v,eval (atFold _) u]

theorem compute (i) {p g} (u : Closed p) (v : Closed g) :
    ap (fold i g) (ap C p) = ap (ap (ap (ap g (code i)) identity) (fold i g)) p := by
  have k := handlerGood i v
  rw [fold,called _ (closedAp cc _),make u,put,eval (putFin _) k]
  change ap (ap (absD fun s => absD (invoke i g s)) (handler i g)) p = _
  rw [eval (inner _ _) k,eval (last _ _ _) u]
  rfl

theorem law (i) {y p g} (w : Closed y) (u : Closed p) (v : Closed g) :
    ap (ap (ap (R i) y) g) (ap C p) =
      ap (ap (ap (ap g (code i)) identity) (ap (ap (R i) y) g)) p := by
  rw [result _ w v,compute _ u v]

end F17.MenuDiagonal.Raw
