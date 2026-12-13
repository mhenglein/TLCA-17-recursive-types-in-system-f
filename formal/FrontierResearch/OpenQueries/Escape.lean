import FrontierResearch.OpenQueries.Evaluation

/-! The single typed constructor retains both equations and defeats
every finite list of the pulse tests. No full recursor is inferred. -/

namespace F17.FiniteSpecialisation.Joint.OpenQueries
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open BooleanPairing.Head (pulse closedPulse)
open Paths.Mixed.Boundary (tower strict)
open Growth (union unionFin)
open Joins (identity ci)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def body := pack a (Tm.app (Tm.var 2) (Tm.app (Tm.app (Tm.var 0) keep) (Probes.field view)))
def offer (l) := val body typesA (termsA l)
theorem closedOffer (l) : Closed (offer l) := closedVal _ va (ra l)

theorem mainCall (l) : run l w = total l (offer l) := by
  unfold run w ctor Probes.shell
  rw [BooleanPairing.Unsafe.startLam,
    val,eval (finVal _ (Tags.change _) (Tags.fixed _)) pointClosed,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedH l),val,val]
  exact applyH l (closedOffer l)

theorem iteratorField (l) :
    ap (val (Probes.field view) typesB (termsB l)) (testK l) =
      node (ap (pipe l) w) := by
  rw [Probes.field,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedK l)]
  simp only [val,tagN]
  change ap (ap (ap (testK l) (code N)) (pipe l)) bot = _
  rw [applyK l (show Closed (code N) from cp _) (closedPipe l) cb]
  exact funext fun _ => propext ⟨And.right,fun h => ⟨triggers l,h⟩⟩

theorem topBranch (l) :
    sub (node (ap (pipe l) w)) (visit (offer l) keyTy (testL l)) := by
  rw [visit,offer,body,pack,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code keyTy) from pointClosed),
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedL l),val,val,val,val,val]
  change sub _ (ap identity (ap (ap (testL l) (val keep typesB (termsB l)))
    (val (Probes.field view) typesB (termsB l))))
  rw [idAt (closedAp (closedAp (closedL l) _) _),
    applyL l (closedVal _ vb (rb l)) (closedVal _ vb (rb l)),bothFields,iteratorField]
  exact fun _ h => .inr h

theorem loop (l) : sub (node (run l w)) (run l w) := by
  refine (liftNode (retains l)).trans ?_
  rw [mainCall]
  exact fun t h => .inr (topBranch l t h)

theorem escapes {l} (g : good l) : ¬ holds (policy l) N initial w := by
  intro p
  exact noLoop (p keyTy pointOk bounds (pointFree _ _) _ (closedH l) (passH g)) (loop l)

theorem control :
    Has 0 [] ctor (.arr (P N) N) ∧ Has 0 [] decode (.arr N (P N)) ∧
    Has 0 [] runI (.all (.arr (K a) (.arr N a))) ∧
    Conv read (Tm.var 0) ∧ Conv fold rhs ∧
    holds full N initial w ∧
    ∀ l, good l → ¬ holds (FiniteWatch.V N l w) N initial w :=
  ⟨typed,types.2.1,types.2.2,recover,iterate,
    normal typed N bot cb (basic _ _ _),fun _ => escapes⟩

end F17.FiniteSpecialisation.Joint.OpenQueries
