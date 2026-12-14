import FrontierResearch.PackageDepth.Necessary

/-! A single positive body produces the required split. Its free variable is lifted under both package binders. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

namespace Body
open Tm
open F17.Stream (liftClosed larger putClosed)
open FiniteSpecialisation.Relative (b)
open FiniteSpecialisation.Check (sound norm)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def pack (t : Ty) := box ((t.liftAt 0).liftAt 0)
def D (t : Ty) := F (pack t)
def algebra (n y : Ty) := Ty.all (.arr (.arr a (n.liftAt 0))
  (.arr (.arr a (y.liftAt 0)) (.arr (D a) (y.liftAt 0))))

-- At x : N(X), postcompose the stored map with j : X → S.
-- ΛA. λu. x[A] (ΛB. λw z. u[B] (λb. j (w b)) z)
def changeMap := gen (lam (EarlierChoice.block (.var 4)) (app (inst (var 1) a)
  (gen (lam (.arr a (.var 3)) (lam (T a)
    (app (app (inst (var 2) a) (lam a (app (var 9) (app (var 2) (var 0))))) (var 0)))))))

-- ΛS X. λj rec p. ΛY. λk. p[Y] (λh x. k h (changeMap x))
def generic := gen (gen (lam (.arr a b) (lam (.arr a (D b)) (lam (D a)
  (gen (lam (.arr (T a) (.arr (pack (.var 2)) a)) (app (inst (var 1) a)
    (lam (T a) (lam (pack b) (app (app (var 2) (var 1)) changeMap))))))))))

theorem genericTyped : Has 0 [] generic (.all (algebra a (D a))) := sound rfl

def step (n : Ty) := inst generic n
def decode (n r) := app (inst r (D n)) (step n)
variable {n : Ty} {r c : Tm}

theorem closed (o : n.ok 0) : D n = F (box n) := by
  simp [D,pack,liftClosed o]

theorem typed (o : n.ok 0) : Has 0 [] (step n) (algebra n (D n)) := by
  have h := Has.inst genericTyped o
  simpa [step,algebra,D,pack,box,EarlierChoice.block,F,T,a,b,RAlg,P,Ty.put,Ty.liftAt,
    liftClosed o,liftClosed (larger o),liftClosed (larger (larger o)),liftClosed (larger (larger (larger o)))] using h

theorem okD (o : n.ok 0) : Ty.ok 0 (D n) := by
  rw [closed o]
  exact NestedChoices.okF (LimitedOffers.okBox o)

theorem decoder (o : n.ok 0) (hr : Has 0 [] r (Interaction.recursion n (D a))) :
    Has 0 [] (decode n r) (.arr n (D n)) := by
  have t := Has.inst hr (okD o)
  have k : Has 0 [] (inst r (D n)) (.arr (algebra n (D n)) (.arr n (D n))) := by
    simpa [algebra,D,pack,box,EarlierChoice.block,F,T,a,b,RAlg,P,Ty.put,Ty.liftAt,
      liftClosed o,liftClosed (larger o),liftClosed (larger (larger o)),liftClosed (larger (larger (larger o))),
      putClosed o,putClosed (larger o),putClosed (larger (larger o)),putClosed (larger (larger (larger o)))] using t
  exact .app k (typed o)
end Body

end F17.PackageDepth
