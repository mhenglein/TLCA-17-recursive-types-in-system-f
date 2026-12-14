import FrontierResearch.ErasedArguments.Controls

/-! A genuine fixed split with different types in the two positions.
The decoder can use the extra identity or discard it. -/
namespace F17.CapturedIdentity
open Tm
open FiniteSpecialisation.Check (norm sound ok)
open FiniteSpecialisation.Relative (a b)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev H := FiniteSpecialisation.Relative.T
def O := Ty.all a
def B := H O
def I := Ty.arr O O
def Y := Ty.all (.arr (.arr B (.arr I a)) a)
def T := H Y

def ident := lam O (var 0)
def fst := lam B (lam I (var 1))
def snd := lam B (lam I (var 0))
def pack := lam B (gen (lam (.arr B (.arr I a))
  (app (app (var 0) (var 1)) ident)))
def takeB (y) := app (inst y B) fst
def takeI (y) := app (inst y I) snd

-- The last parameter is used in context x,p,r,j,k,y.
def adapter (u f) :=
  gen (lam (.arr a u) (lam (.arr a b) (lam (P a)
    (app (app (app (inst (var 3) a)
      (lam a (app f (app (var 3) (var 0))))) (var 1)) (var 0)))))

def unpack (hold : Bool) := lam Y (if hold then
    gen (lam (RAlg O a) (app (inst (takeB (var 1)) a) (adapter O (takeI (var 5)))))
    else takeB (var 0))

def send (u v f) := lam (H u)
  (gen (lam (RAlg v a) (app (inst (var 1) a) (adapter u f))))
def enc := send B Y pack
def dec (hold) := send Y B (unpack hold)

theorem pairHas : Has 0 [] pack (.arr B Y) := sound rfl
theorem readHas (s) : Has 0 [] (unpack s) (.arr Y B) := by cases s <;> exact sound rfl
theorem encHas : Has 0 [] enc (.arr (H B) T) := sound rfl
theorem decHas (s) : Has 0 [] (dec s) (.arr T (H B)) := by cases s <;> exact sound rfl

theorem round (s) : Conv (app (dec s) (app enc (var 0))) (var 0) := by
  cases s
  · apply Conv.trans (norm 42 _).property
    apply Conv.trans _ (Conv.etaTy (var 0))
    refine Conv.gen (Conv.trans ?_ (Conv.eta (RAlg B a) (inst (var 0) a)))
    exact .lam _ (.app .refl (CarrierAmplification.Full.cancel _ _ _))
  · apply Conv.trans (norm 42 _).property
    apply Conv.trans _ (Conv.etaTy (var 0))
    refine Conv.gen (Conv.trans ?_ (Conv.eta (RAlg B a) (inst (var 0) a)))
    refine .lam (RAlg B a) (.app .refl
      (Conv.trans ?_ (CarrierAmplification.Full.cancel (.arr a B) (.arr a b) (P a))))
    refine .gen (.lam (.arr a B) (.lam (.arr a b) (.lam (P a) ?_)))
    refine .app (.app (.app .refl (.lam _ ?_)) .refl) .refl
    apply Conv.trans _ (Conv.etaTy (app (var 3) (var 0)))
    refine Conv.gen (Conv.trans ?_ (Conv.eta ?_ (inst (app (var 3) (var 0)) a)))
    exact .lam _ (.app .refl (CarrierAmplification.Full.cancel _ _ _))

theorem split (s) : Embeds 0 (H B) T enc (dec s) :=
  ⟨ok rfl,ok rfl,encHas,decHas s,round s⟩

theorem other : B ≠ T := by decide

end F17.CapturedIdentity
