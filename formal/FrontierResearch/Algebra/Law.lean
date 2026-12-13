import FrontierResearch.Algebra.Step

namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Tags (sound val upTm upTy)
open Tm

/-- Weaken under the fresh type variable Y and the two extra term
variables g (index 1) and x (index 0). -/
def under (m : Tm) := ((m.liftTy 0).liftAt 0).liftAt 0
def foldAt (r : Tm) := app (inst (under r) (.var 0)) (var 1)

/-- The open equation at a variable result type. No law for a
specialized decoder, or for the opposite composite, is required. -/
def Law (t : Ty) (c r : Tm) : Prop :=
  let u := t.liftAt 0
  Conv (app (foldAt r) (app (under c) (var 0)))
    (app (app (app (inst (var 1) u) (inst ident u)) (foldAt r)) (var 0))

def useR (r : Tm) (g v : D) : D := ap (ap (Fibre.run r v) bot) g
def env (x g : D) := insert 0 x (insert 0 g (fun _ => x))
def types := insert 0 bot (fun _ => bot)

theorem up (m x g) : val (under m) types (env x g) = Fibre.run m x := by
  rw [under,env,upTm,upTm,types,upTy]; rfl

theorem tagZero (t : Ty) : Tags.tag (t.liftAt 0) types = bot := by
  rw [types,Tags.tagUp]
  cases t <;> rfl

theorem applies (r x g) :
    val (foldAt r) types (env x g) = useR r g x := by
  change ap (ap (val (under r) types (env x g)) bot) g = _
  rw [up]; rfl

theorem lawValue {t c r} (h : Law t c r) (i k b) {x} (hx : Closed x) (hk : Closed k) :
    ap (useR r (step i k b) x) (Fibre.run (app c (var 0)) x) = ap k (obs x i b) := by
  let g := step i k b
  have gc := stepGood i b hk
  have vt : Valid types := by
    rw [types,insert_zero]
    exact Valid.pushD (fun _ => cb) cb
  have ve : Valid (env x g) := by
    rw [env,insert_zero,insert_zero]
    exact Valid.pushD (Valid.pushD (fun _ => hx) gc) hx
  have e := sound h vt ve
  have a : val (inst ident (t.liftAt 0)) types (env x g) = identity := by
    rw [val,tagZero]
    exact eval (constFin identity) cb
  change ap (val (foldAt r) types (env x g)) (ap (val (under c) types (env x g)) x) =
    ap (ap (ap (ap g (Tags.tag (t.liftAt 0) types)) (val (inst ident (t.liftAt 0)) types (env x g)))
      (val (foldAt r) types (env x g))) x at e
  rw [applies,up,tagZero,a] at e
  have z : Closed (useR r g x) := closedAp (closedAp (Fibre.okRun _ _ hx) _) _
  have idc : Closed identity := closedAbs finId (fun _ h => h)
  refine e.trans ?_
  rw [show g = step i k b from rfl,runStep _ _ _ cb idc z hx]
  exact congrArg (ap k) (eval finId (closedAp (closedAp hx _) _))

end F17.Algebra
