import FrontierResearch.BooleanPairing.Full

namespace F17.BooleanPairing.Witness
open Tm F17.Stream
open FiniteSpecialisation (a)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Rec := Ty.all (body T)
-- Inside the two term abstractions: t, g, previous.
def layer := lam Rec (gen (lam (alg T a) (lam T
  (app (app (app (inst (var 1) T) (inst ident T)) (app (inst (var 2) a) (var 1)))
    (app D (var 0))))))

theorem layerTyped : Has 0 [] layer (.arr Rec Rec) := FiniteSpecialisation.Check.sound rfl

def runAt (r : Tm) := app (inst r a) (var 1)
def rhs (r : Tm) := app (app (app (inst (var 1) T) (inst ident T)) (runAt r)) (var 0)

theorem unfoldOnce {r} (h : Has 0 [] r Rec) :
    Conv (app (runAt (app layer r)) (app C (var 0))) (rhs r) := by
  apply Conv.trans _ (Conv.app (Conv.refl (x :=
    app (app (inst (var 1) T) (inst ident T)) (runAt r))) reader.left)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  have v : Has 0 [] D (.arr T (F T)) := reader.decode
  simp [Tm.put,Tm.putTy,still h,(typeFree h).1,(typeFree h).2,subst h,subst v,
    (typeFree v).2]
  exact Conv.refl

theorem neverFixed {r} (h : Has 0 [] r Rec) : ¬ Conv (runAt (app layer r)) (runAt r) := by
  intro e
  apply noFull reader.code h
  have k := (Conv.app e.symm (Conv.refl (x := app C (var 0)))).trans (unfoldOnce h)
  simpa only [law,BooleanPairing.call,runAt,rhs,a,(typeFree h).1,(typeFree reader.code).1,
    liftClosed ok] using k

def approx : Nat → Tm
  | 0 => one
  | k+1 => app layer (approx k)

theorem typedAt (k) : Has 0 [] (approx k) Rec := by
  induction k with
  | zero => exact oneTyped
  | succ k ih => exact .app layerTyped ih

theorem finiteDepth (k) :
    Conv (app (runAt (approx (k+1))) (app C (var 0))) (rhs (approx k)) ∧
    ¬ Conv (runAt (approx (k+1))) (runAt (approx k)) :=
  ⟨unfoldOnce (typedAt k),neverFixed (typedAt k)⟩

end F17.BooleanPairing.Witness
