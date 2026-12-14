import FrontierResearch.ReplyFinite.Syntax

/-! The operation at L D can imitate all constants, but the two uses
of q are both at D. Calling q under an earlier B works as well. -/
namespace F17.ReplyFinite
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

open Tm

def wrappedBody := app (app (var 1) (ReplyRange.c ReplyGrowth.body))
  (lam (FiniteSpecialisation.Joint.K a) (ReplyGrowth.body.liftAt 0))

theorem wrappedOK : check 0 0 wrappedBody = true := rfl

theorem wrapped {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor ReplyGrowth.wrapped) r :=
  excludes (body := P a) ReplyGrowth.wrappedTyped .refl wrappedOK hr

def recover := app decode (app (ctor ReplyGrowth.wrapped) (var 0))
def iterate := app foldI (app (ctor ReplyGrowth.wrapped) (var 0))

theorem controls :
    Has 0 [] (ctor ReplyGrowth.wrapped) (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧ ¬ Algebra.Law N (ctor ReplyGrowth.wrapped) Probes.control := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_,Probes.inhabited,wrapped Probes.inhabited⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

-- q[B] (b ∘ f) (g ∘ a) l, with the necessary changes of type.
def viaB := call (var 0) (.var 2)
  (lam (.var 2) (app (var 3) (app (var 10) (var 0))))
  (lam a (app (var 9) (app (var 4) (var 0)))) (var 7)
def olderBody := app (app (var 1) (ReplyRange.c viaB))
  (lam (FiniteSpecialisation.Joint.K a) (viaB.liftAt 0))
def older := lam (Q a) olderBody

theorem olderTyped : Has 4 ΓD older (H a) := FiniteSpecialisation.Check.sound rfl
theorem olderExclusion {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (ctor older) r :=
  excludes (b := olderBody) (body := P a) olderTyped .refl rfl hr

-- These controls test the independent indices under both binders.
theorem scopes :
    check 0 0 (gen (lam a (inst (var 1) (.arr a a)))) = true ∧
    check 0 0 (gen (lam a (inst (var 1) a))) = false ∧
    check 0 0 (gen (lam a (inst (var 1) (.var 1)))) = true ∧
    check 0 0 (gen (lam a (var 1))) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end F17.ReplyFinite
