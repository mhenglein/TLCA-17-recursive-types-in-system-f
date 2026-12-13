import FrontierResearch.FiniteSpecialisation.Check
import FrontierResearch.Mendler

namespace F17.FiniteSpecialisation.Relative
open Tm
def a := Ty.var 0
def b := Ty.var 1
def T (u : Ty) := Ty.all (.arr (RAlg (u.liftAt 0) a) a)
-- k,p,e
def make := lam (.arr (T a) a) (lam (P (T a)) (gen (lam (RAlg b a)
  (app (app (app (inst (var 0) (T b)) (var 2))
    (lam (T b) (app (inst (var 0) a) (var 1)))) (var 1)))))
-- p,f,j,y,s,d
def adapt := gen (lam (.arr a (.var 2)) (lam (.arr a b) (lam (P a)
  (app (app (app (inst (var 4) a)
    (lam a (app (var 6) (app (var 3) (var 0))))) (var 1)) (var 0)))))
def runR := lam (.arr a (T a)) (gen (lam (RAlg (T b) a) (lam (T b)
  (app (inst (var 0) a) adapt))))
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem types : Has 1 [] make (.arr (.arr (T a) a) (.arr (P (T a)) (T a))) ∧
    Has 1 [] runR (.arr (.arr a (T a)) (RType (T a))) :=
  ⟨Check.sound rfl, Check.sound rfl⟩

-- Y,U and p,s,d,e. The only difference from the full law is composite.
def ctx := [P (T b), RAlg (T b) a, Ty.arr b (T b), Ty.arr (T b) b]
def foldR := app (inst (app (runR.liftTy 0) (var 2)) a) (var 1)
def lhs := app foldR (app (app (make.liftTy 0) (var 3)) (var 0))
def composite := lam (T b) (app (var 3) (app (var 4) (var 0)))
def rhs (j : Tm) := app (app (app (inst (var 1) (T b)) j) foldR) (var 0)
theorem openTypes : Has 2 ctx lhs a ∧ Has 2 ctx (rhs composite) a :=
  ⟨Check.sound rfl, Check.sound rfl⟩
theorem equation : Conv lhs (rhs composite) := by
  apply Conv.trans (Check.norm 24 lhs).property
  exact (Check.norm 24 (rhs composite)).property.symm
end F17.FiniteSpecialisation.Relative
