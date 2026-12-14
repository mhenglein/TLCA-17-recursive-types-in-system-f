import FrontierResearch.LayerRecovery.Trees
import FrontierResearch.Tower.Branch

/-! A different first map triggers only if the very algebra
consuming the transformed request is already greatest. -/
namespace F17.LayerRecovery
open Tm Pure.Model Diagonal
open Tags (ap absD eval closedAbs closedAp absEq bot cb cp constFin)
open CarrierAmplification (request closedRequest)
open Tower.Option (marker markerClosed markerLive blind)

def constant (x : D) := absD (fun _ => x)
def ask (b : Ty) (x p : D) := request b (constant x) p

theorem constClosed {x} (cx : Closed x) : Closed (constant x) :=
  closedAbs (constFin _) (fun _ _ => cx)

theorem different (b p) (cp' : Closed p) : ask b marker p ≠ ask b bot p := by
  intro e
  have h := congrArg (fun z => ap (ap z (code b)) ExactStep.step) e
  unfold ask at h
  simp only [CarrierAmplification.run _ _ _ _ ExactStep.closedStep,CarrierAmplification.invoke,
    ExactStep.run (show Closed (code b) from cp _) (constClosed markerClosed) cb cp',
    ExactStep.run (show Closed (code b) from cp _) (constClosed cb) cb cp'] at h
  have k := congrArg (fun z => ap z bot) (ExactStep.fields h).2.1
  rw [constant,constant,eval (constFin _) cb,eval (constFin _) cb] at k
  exact markerLive k

def roll (t l g : D) := absD (fun x => ap (ap (ap x t) l) g)

theorem rollFin (t l g) : Tags.Fin (fun x => ap (ap (ap x t) l) g) :=
  Tags.finAp (Tags.finAp (Tags.finAp Tags.Boundary.finId (constFin _))
    (constFin _)) (constFin _)

theorem rollClosed (t l g) : Closed (roll t l g) :=
  closedAbs (rollFin _ _ _) (fun _ h => closedAp (closedAp (closedAp h _) _) _)

theorem constRun {x} (c : Closed x) (t l g) :
    composeD (roll t l g) (constant x) = constant (ap (ap (ap x t) l) g) := by
  apply absEq
  intro y cy
  rw [constant,eval (constFin _) cy,roll,eval (rollFin _ _ _) c]

theorem output (b j p) :
    ap (raw I make) (request b j p) =
    absD (fun t => absD (fun l => absD (fun g => ap g
      (ap (ap (ap (ap (raw I mapH) (tag N (push t (coded (base I))))) t)
        (roll t l g)) (request b j p))))) := by
  rw [raw,make,Tower.node,appLam _ _ _ _ (closedRequest _ _ _)]
  rfl

theorem same (b p) (c : Closed p) :
    ap (raw I make) (ask b marker p) = ap (raw I make) (ask b bot p) := by
  rw [ask,ask,output,output]
  apply absEq
  intro t ct
  apply absEq
  intro l cl
  apply absEq
  intro g cg
  have tagOk := closedTag N ((valid (base I)).pushD ct)
  have k := rollClosed t l g
  rw [onRequest _ tagOk ct k (constClosed markerClosed) c,
    onRequest _ tagOk ct k (constClosed cb) c,constRun markerClosed,constRun cb]
  exact blind ct cl cg (fun a => ask b a p)

theorem noDecoder {d} : ¬ Embeds 0 (FiniteSpecialisation.Relative.T N) N make d := by
  intro h
  have u := CarrierAmplification.inverse h I (closedRequest I (constant marker) bot)
  have v := CarrierAmplification.inverse h I (closedRequest I (constant bot) bot)
  exact different I _ cb (u.symm.trans ((congrArg (ap (raw I d)) (same I _ cb)).trans v))

end F17.LayerRecovery
