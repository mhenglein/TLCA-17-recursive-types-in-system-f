import FrontierResearch.SimultaneousRetractions.Through
import FrontierResearch.LayerRecovery.Semantic

/-! Evaluate the actual transported handler only at a bottom field,
a constant call and a bottom payload. -/
namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (ap absD bot cb cp closedAbs closedAp eval constFin finAp absEq)
open Diagonal (code vv val coded base valid closedVal)
open LayerRecovery (appLam appGen)
open FiniteSpecialisation (a)

def env (k f g : D) := push g (push f (push bot (push k Stream.Raw.empty)))
def moved (k f g : D) := val transport (coded (base vv)) (env k f g)
def change (k f g : Row) : Row := fun j => moved (k j) (f j) (g j)

theorem goodMoved {k f g} (u : Closed k) (v : Closed f) (w : Closed g) :
    Closed (moved k f g) :=
  closedVal _ (valid _) ((((Stream.Raw.valid.pushD u).pushD cb).pushD v).pushD w)

theorem goodChange {k f g} (u : good k) (v : good f) (w : good g) :
    good (change k f g) := fun j => goodMoved (u j) (v j) (w j)

def const (y : D) := absD fun _ => y
theorem constGood {y} (h : Closed y) : Closed (const y) :=
  closedAbs (constFin _) fun _ _ => h

def firstSlot (k f g y : D) :=
  val (.lam a forward) (push (code vv) (coded (base vv)))
    (push bot (push (const y) (push bot (env k f g))))

def secondSlot (k f g y : D) :=
  val (.lam a (.app (.var 5) (.app (.var 2) (.var 0)))) (push (code vv) (coded (base vv)))
    (push bot (push (const y) (push bot (env k f g))))

theorem strict (k f g y) : firstSlot k f g y = bot := by
  unfold firstSlot forward applyV
  apply absEq (g := fun _ => bot)
  intro x _
  apply absEq (g := fun _ => bot)
  intro t _
  apply absEq (g := fun _ => bot)
  intro u _
  apply absEq (g := fun _ => bot)
  intro l _
  simp only [val,push,env,Tags.apBot]

theorem constantAt (k f g y) : secondSlot k f g y = const (ap f y) := by
  unfold secondSlot const
  rw [val]
  apply absEq
  intro x cx
  change ap f (ap (const y) x) = _
  rw [const,eval (constFin _) cx]

theorem testAt (k f g) {y} (cy : Closed y) :
    ap (ap (ap (ap (moved k f g) (code vv)) bot) (const y)) bot =
      ap g (take k f y) := by
  rw [moved,transport,appGen _ _ _ (show Closed (code vv) from cp _),appLam _ _ _ _ cb,
    appLam _ _ _ _ (constGood cy),appLam _ _ _ _ cb]
  change ap g (ap (ap (ap (ap k (code vv)) (firstSlot k f g y))
    (secondSlot k f g y)) bot) = _
  rw [strict,constantAt]; rfl

theorem testChange (k f g) : transportTest k f g (change k f g) := by
  intro y cy
  rw [insertAt _ _ cy]
  exact funext fun j => testAt (k j) (f j) (g j) (cy j)

end F17.SimultaneousRetractions
