import FrontierResearch.ReplyGrowth.Package

/-! A typed call at P D. Both previous sufficient conditions fail.
The decoder and iterator remain unchanged. -/
namespace F17.ReplyGrowth
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment
  absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low read readClosed readAt readPass constant constClosed constPass ΓD Good)
open Layered.Request

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tm
def takeAtId (p : Tm) := app (inst p (.arr a a)) identA
def extract := lam (P a) (takeAtId (var 0))
def inject := lam a (gen (lam a (var 1)))
def choose := lam (P (P a)) (lam (.arr (FiniteSpecialisation.Joint.K (P a)) (P a))
    (takeAtId (var 1)))
def exampleReply := direct (P a) extract inject choose
def exampleCtor := ctor exampleReply
def recover := app decode (app exampleCtor (var 0))
def iterate := app foldI (app exampleCtor (var 0))

theorem typed : Has 4 ΓD exampleReply (H a) := FiniteSpecialisation.Check.sound rfl

theorem equations :
    Has 0 [] exampleCtor (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

theorem excludes {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N exampleCtor r :=
  allTypes (E := P a) (x := extract) (y := inject) (l := choose)
    (body := P a) typed .refl hr

theorem outside :
    (∀ T e u, ¬ Factors exampleReply T e u) ∧
    ∀ f g l, ¬ Conv exampleReply (direct a f g l) :=
  ⟨fun _ _ _ => outsideFactors,fun _ _ _ => outsideTag (E := P a) (by intro e; contradiction) _ _ _ _ _ _⟩

theorem earlier {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N Live.ctor r ∧ ¬ Algebra.Law N ReplyRange.ctor r ∧
    ¬ Algebra.Law N (ctor ReplyFunctions.simple) r :=
  ⟨exclude (body := P a) (fixedMap ReplyFunctions.live) hr,
    exclude (body := P a) (fixedMap ReplyFunctions.pointwise) hr,
    allTypes (E := a) (x := identA) (y := identA) (l := var 1)
      (body := P a) ReplyFunctions.simpleTyped .refl hr⟩

end F17.ReplyGrowth
