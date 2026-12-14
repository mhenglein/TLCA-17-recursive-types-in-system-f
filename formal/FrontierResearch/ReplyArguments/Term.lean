import FrontierResearch.ReplyFinite.Combined

/-! The new reply opens q at a local variable. Only the first map
uses the packaged result at D. Both maps at Z are constant. -/
namespace F17.ReplyArguments
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open ReplyRange (const cc kc finConst arg)
open Layered (constant constClosed readAt)
open Tm

def d := ReplyGrowth.body
-- Under Z and z:Z, q is now at term index one.
def fst := lam a (((d.liftTy 0).liftAt 0).liftAt 0)
def snd := lam (.var 1) (var 1)
def last := lam (P a) (lam (.arr (FiniteSpecialisation.Joint.K a) a) (var 2))
def use := call (var 1) a fst snd last
def reader := gen (lam a use)
def other := lam (FiniteSpecialisation.Joint.K a) (d.liftAt 0)
def body := app (app (var 1) reader) other
def reply := lam (Q a) body
def make := ctor reply
def recover := app decode (app make (var 0))
def iterate := app foldI (app make (var 0))

theorem typed : Has 4 ΓD reply (H a) := FiniteSpecialisation.Check.sound rfl
theorem localTag : ReplyFinite.check 0 0 body = false := rfl

theorem controls :
    Has 0 [] make (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

-- At every semantic tag t and every argument z, the reader sends
-- the constant function with value d(q) to the package.
def child (q : D) (ζ s : Env) (t z : D) :=
  Tags.val use (push t ζ) (push z (push q s))
def prior (q : D) (ζ s : Env) := Tags.val d ζ (push q s)

theorem childAt (q ζ s t z) :
    child q ζ s t z = ap (ap (ap (ap q t) (const (prior q ζ s))) (const z)) (const (const z)) := by
  have f : Tags.val fst (push t ζ) (push z (push q s)) = const (prior q ζ s) := by
    rw [fst,Tags.val]
    apply Tags.absEq
    intro x _
    rw [← insert_zero x,Tags.upTm,← insert_zero z,Tags.upTm,← insert_zero t,Tags.upTy]
    rfl
  rw [child,use,call,Tags.val,Tags.val,Tags.val,f]
  rfl

theorem useAt {q t z : D} (ct : Closed t) (cz : Closed z) (ζ s) :
    ap (ap (Tags.val reader ζ (push q s)) t) z = child q ζ s t z := by
  rw [reader,Tags.val,eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) ct,arg _ _ _ _ cz]
  rfl

end F17.ReplyArguments
