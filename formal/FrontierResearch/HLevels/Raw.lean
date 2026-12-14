import FrontierResearch.HLevels.Boundary

/-! Forget typing and the same constructor has an exact β decoder.
The graph calculation uses the open equation and arbitrary closed
arguments. The decoder cannot have the required System F type. -/
namespace F17.HLevels
open Tm F17.Stream Pure.Model Diagonal
open LimitChoices.Iteration (M wrap typed ok)
open Tags (ap bot cb apBot)
open LayerRecovery (term appLam)
open FiniteSpecialisation.Check (norm)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def project := gen (lam (.arr (.var 0) body) (lam (FiniteSpecialisation.Relative.T (.var 0)) (var 0)))
def unchecked := lam M (app (inst (var 0) body) project)

theorem untyped : LeftInv unchecked wrap := by
  unfold LeftInv
  apply Conv.trans (norm 6 _).property
  exact .refl

theorem notTyped : ¬ Has 0 [] unchecked (.arr M body) :=
  fun h => Layered.IteratorH.noSplit ⟨shape,ok,typed,h,untyped⟩

theorem allInputs {x} (cx : Closed x) :
    ap (raw I unchecked) (ap (raw I wrap) x) = x := by
  have r := sound untyped (valid (base I)) (Stream.Raw.valid.pushD cx)
  have c := upTm unchecked 0 x (coded (base I)) Stream.Raw.empty
  rw [show unchecked.liftAt 0 = unchecked from rfl,insert_zero] at c
  rw [val,val,val,c,term typed] at r
  exact r

theorem injective {x y} (cx : Closed x) (cy : Closed y)
    (h : ap (raw I wrap) x = ap (raw I wrap) y) : x = y :=
  (allInputs cx).symm.trans ((congrArg (ap (raw I unchecked)) h).trans (allInputs cy))

def fixed (x : D) := ap (raw I rebuild) x = x

theorem firstHas : Has 0 [] first (.arr state M) := Tower.fstHas ok shape

theorem empty : fixed bot := by
  have e := sound (compApply (a := M) firstHas.bound viewHas.bound (var 0))
    (valid (base I)) (Stream.Raw.valid.pushD cb)
  change ap (val rebuild _ _) bot = ap (val first _ _) (ap (val view _ _) bot) at e
  rw [term rebuildHas,term firstHas,term viewHas] at e
  apply Eq.trans e
  rw [raw,raw,view,appLam _ _ _ _ cb,val,val,val,show push bot Stream.Raw.empty 0 = bot from rfl,
    apBot,apBot]
  change ap (val (lam _ _) _ _) bot = bot
  rw [appLam _ _ _ _ cb,val,val,val,show push bot Stream.Raw.empty 0 = bot from rfl,apBot,apBot]

theorem encoded (n) {x} (cx : Closed x) : fixed (ap (raw I (store n)) x) := by
  have h := sound (levels n).2 (valid (base I)) (Stream.Raw.valid.pushD cx)
  rw [val,val,val,term rebuildHas,term (levels n).1.code] at h
  exact h

theorem rawOut {x} (cx : Closed x) :
    ap (raw I out) (ap (raw I wrap) x) = ap (raw I (LayerRecovery.action.map M M rebuild)) x := by
  have h := sound (extracted (var 0)) (valid (base I)) (Stream.Raw.valid.pushD cx)
  change ap (val out _ _) (ap (val wrap _ _) x) =
    ap (val (LayerRecovery.action.map M M rebuild) _ _) x at h
  rw [term outHas,term typed,term mapHas] at h
  exact h

theorem rawRebuild {x} (cx : Closed x) :
    ap (raw I rebuild) (ap (raw I wrap) x) =
    ap (raw I wrap) (ap (raw I (LayerRecovery.action.map M M rebuild)) x) := by
  have h := sound (rebuilt (var 0)) (valid (base I)) (Stream.Raw.valid.pushD cx)
  change ap (val rebuild _ _) (ap (val wrap _ _) x) =
    ap (val wrap _ _) (ap (val (LayerRecovery.action.map M M rebuild) _ _) x) at h
  rw [term rebuildHas,term typed,term mapHas] at h
  exact h

end F17.HLevels
