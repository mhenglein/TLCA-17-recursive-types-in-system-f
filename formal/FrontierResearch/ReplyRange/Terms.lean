import FrontierResearch.ReplyRange.Operations

/-! Only the reply differs from Live.ctor. -/
namespace F17.ReplyRange
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin finAp eval absEq eta
  closedVal finVal fixed change extendAt)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (low name add seed large)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tm
def wk (t : Tm) := t.liftAt 0
def c (t : Tm) := gen (lam a (wk (t.liftTy 0)))
def get (J : Ty) (u v j y x : Tm) :=
  app u (app (app j (c (app v x))) (lam (FiniteSpecialisation.Joint.K J) (wk y)))
def tab (J : Ty) (u v j o t : Tm) :=
  let r := c (app v o)
  app (app j r) (lam (FiniteSpecialisation.Joint.K J)
    (app (wk v) (app (wk t) (app (wk u)
      (app (app (inst (var 0) J) (lam J (var 0))) (wk r))))))

def move (I J A : Ty) (u v l u' v' l' o : Tm) :=
  lam I (tab J (wk u') (wk v') (wk l') (wk o)
    (lam A (get I (wk (wk u)) (wk (wk v)) (wk (wk l)) (var 1) (var 0))))

-- Under j,v,u,x,q,l,b,a,z,n,k,l₀,g,f,h,p and types E,D,Z,B,A.
def fwd := move a (.var 1) (.var 4) (var 2) (var 1) (var 0) (var 7) (var 6) (var 5) (var 3)
def back := move (.var 1) a (.var 4) (var 7) (var 6) (var 5) (var 2) (var 1) (var 0) (var 3)
def dummy := app (inst (app (inst (var 11) (.var 1)) (var 4)) (.var 3)) (var 10)
def last :=
  let o := app (inst (app (inst (var 15) (.var 4)) (var 3)) (.var 4)) (var 14)
  lam (P a) (lam (.arr (FiniteSpecialisation.Joint.K a) a) (wk (wk (app (var 1) o))))
def applied := call (var 4) a fwd back last
def inside := get (.var 1) (var 7) (var 6) (var 5) applied (var 3)

-- Under q,l,b,a,z,n,k,l₀,g,f,h,p and types D,Z,B,A.
def reply := lam (Q a) (tab a (var 3) (var 2) (var 1) dummy
  (lam (.var 3) (app (var 11) (pack (.var 3) inside))))

def query := pack (.var 2) (app (var 2) (app (inst (var 4) a) reply))
def ask := gen (lam a (app (var 4) (app (var 6) query)))
def view := lam N (app (app (var 2) ask) Live.direct)
def ctor := Probes.shell view

theorem replyTyped : Has 4 Layered.ΓD reply (H a) := FiniteSpecialisation.Check.sound rfl
theorem typed : Has 0 [] ctor (.arr (P N) N) := FiniteSpecialisation.Check.sound rfl

def read := app decode (app ctor (var 0))
def fold := app foldI (app ctor (var 0))
theorem equations :
    Has 0 [P N] read (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] fold a ∧
    Conv read (var 0) ∧ Conv fold rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 read).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 fold).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

end F17.ReplyRange
