import FrontierResearch.LivePackage.Samples
import FrontierResearch.OpenResidual.Shadow

/-! A polymorphic field shared by the two readings in #74.
The open constructor argument p and the argument v supplied to the
iterator may differ. In the ordinary reading they coincide. -/
namespace F17.FiniteSpecialisation.Joint.Fresh
open Tm Diagonal

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

-- k,l,g,f,h,p,v,d and B,A,Z. The reader still sees p.
def mapped := lam (.var 2) (app (Live.view.liftAt 0) (app (var 8) (var 0)))
def field := lam (K a) (app (app (inst (var 0) (.var 2)) mapped) (var 6))
def param := gen (lam (.arr a N) (lam (P a) (lam (P N)
  (gen (lam (H a) (app (var 0) (pack a
    (app (var 2) (app (app (var 0) keep) field)))))))))
def shape := Ty.all (.arr (.arr a N) (.arr (P a) (.arr (P N) N)))
def original := app (app (app (inst param N) (lam N (var 0))) (var 0)) (var 0)
def shadow := app (app (inst param (other N)) (var 2)) (var 1)

theorem typed : Has 0 [] param shape := Check.sound rfl
theorem inputs :
    Has 0 [P N] original N ∧ Has 0 [P N] (app Live.ctor (var 0)) N ∧
    Has 0 [P N,P (other N),.arr (other N) N] (app shadow (var 0)) N :=
  ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl⟩
theorem restored : Conv original (app Live.ctor (var 0)) := by
  apply Conv.trans (Check.norm 44 original).property
  exact (Check.norm 44 (app Live.ctor (var 0))).property.symm

def onlyVars : Tm → Bool
  | .var _ => true
  | .app f x => onlyVars f && onlyVars x
  | .inst f (.var _) => onlyVars f
  | .inst _ _ => false
  | .lam _ x | .gen x => onlyVars x

theorem uses : onlyVars param = true := rfl

end F17.FiniteSpecialisation.Joint.Fresh
