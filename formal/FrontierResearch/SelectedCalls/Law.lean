import FrontierResearch.SharedIteration.Quantified

namespace F17.SelectedCalls
open Tm FiniteSpecialisation
open FiniteSpecialisation.Joint (N P decode runI make)

/-- A selector may be supplied by the step, after it has received its payload. -/
def Sel := Ty.all (.arr (P a) a)
def Step (y : Ty) :=
  let b := y.liftAt 0
  Ty.all (.arr (.arr a N) (.arr (.arr Sel b) (.arr (P a) b)))
def TypeR := Ty.all (.arr (Step a) (.arr N a))

def child (s : Tm) (x : Ty) (p : Tm) := app (inst s x) p
def ask (j r p : Tm) :=
  app (app (app (inst j N) (lam N (var 0))) r) p

-- The two inputs of h come from the same selector at different types.
-- Free j. Under the inner lambda: u,t,q,h,j. Type variables: X,Y.
def kernel :=
  let view := app decode (var 0)
  let calls := lam Sel (app (app (var 3) (child (var 0) a (var 2)))
                           (child (var 0) N (app decode (var 1))))
  gen (lam (.arr a (.arr N (.var 1))) (lam (P a) (lam N (ask (var 3) calls view))))

-- Free j, Y. The iteration result takes one further argument of type N.
def iter := app (inst runI (.arr N a)) kernel
def recur :=
  gen (lam (Step a) (lam N (app (app (iter.liftAt 0) (var 0)) (var 0))))

-- Open Y, p : P N, j : Step Y. Under u the input p has index 1.
def atStep := app (inst recur a) (var 1)
def left := app atStep (app make (var 0))
def right := ask (var 1) (lam Sel (app (atStep.liftAt 0) (child (var 0) N (var 1)))) (var 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem typed :
    Has 1 [Step a] kernel (Joint.K (.arr N a)) ∧ Has 0 [] recur TypeR ∧
    Has 1 [P N,Step a] left a ∧ Has 1 [P N,Step a] right a :=
  ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl, Check.sound rfl⟩

/-- Intermediate expression after iteration. The second copy of the child
    and the outer payload still contain the decoder. -/
def join (p' p : Tm) :=
  let f := (iter.liftAt 0).liftAt 0
  let u := child (var 0) N
  ask (var 1) (lam Sel (app (app f (u (var 1))) (u p'))) p
def decoded (i : Nat) := app decode (app make (var i))

theorem iteration : Conv left (join (decoded 1) (decoded 0)) := by
  apply Conv.trans (Check.norm 24 left).property
  exact (Check.norm 24 (join (decoded 1) (decoded 0))).property.symm

theorem recoverOne : Conv (decoded 1) (var 1) := by
  apply Conv.trans _ ((Joint.expandN (var 1)).property)
  exact (Check.norm 32 (decoded 1)).property

theorem selected : Conv left right := by
  refine iteration.trans (.trans ?_ (.trans (Check.norm 24 (join (var 1) (var 0))).property
    (Check.norm 24 right).property.symm))
  exact .app (.app .refl (.lam Sel (.app .refl (.app .refl recoverOne)))) Joint.split

theorem separate : Has 0 [] recur TypeR ∧ Conv left right ∧
    Has 0 [] Joint.Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N make r :=
  ⟨typed.2.1, selected, Joint.Probes.inhabited, fun _ => Joint.Probes.noJoint⟩

end F17.SelectedCalls
