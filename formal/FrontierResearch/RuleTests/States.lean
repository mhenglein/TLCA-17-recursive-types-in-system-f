import FrontierResearch.RuleTests.Rules

/-! A fixed family of graph inputs. Neither the constructor nor the
state function receives the table, which lives in the policy only. -/
namespace F17.RuleTests
open Pure.Model Diagonal
open Tags (Can ap absD closedAbs closedAp constFin finAp eval bot cb)
open Tags.Boundary (finId)
open Halving (packFin)
open CarrierAmplification (copy copyAt closedRequest)

def body (c : D) (b : Ty) (g s : D) := ap c (payload b g s)
def update (c b g) := absD (body c b g)
def unwrap (p : D) := ap (ap p bot) bot
def source (c b) := absD fun p => update c b (unwrap p)
def graph (c b) := Height.limit (source c b)
def states (n c b) := graph (raw n c) b

theorem sendFin {s} (h : Tags.Fin s) : Tags.Fin fun y => copy (header (s y)) :=
  fun x a => packFin (packFin (constFin _) h) (constFin _) x (cod (cod a))

theorem payloadFin {s g} (u : Tags.Fin g) (v : Tags.Fin s) (b) :
    Tags.Fin fun y => payload b (g y) (s y) :=
  fun x a => finAp (finAp (finAp (constFin _) (actFin u)) (constFin _))
    (sendFin v) x (cod (cod a))

theorem bodyFin (c b g) : Tags.Fin (body c b g) :=
  finAp (constFin _) (payloadFin (constFin _) finId _)

theorem updateFin (c b) : Tags.Fin fun p => update c b (unwrap p) :=
  fun x a => finAp (constFin c) (payloadFin
    (finAp (finAp finId (constFin _)) (constFin _)) (constFin (hull (dom a))) b) x (cod a)

theorem sourceClosed {c} (h : Closed c) (b) : Closed (source c b) :=
  closedAbs (updateFin _ _) fun _ _ =>
    closedAbs (bodyFin _ _ _) fun _ _ => closedAp h _

theorem closed (n c b) : Closed (states n c b) :=
  Height.limitClosed (sourceClosed (closedRaw _ _) _)

theorem atState (n c b) {s} (h : Closed s) :
    ap (states n c b) s = ap (raw n c) (payload b (states n c b) s) := by
  have x := closed n c b
  have e : Height.next (source (raw n c) b) (states n c b) = states n c b := Height.fixed _
  rw [Height.next,source,eval (updateFin _ _) (Height.constClosed x),unwrap,Height.constP,
    eval (constFin _) cb,eval (constFin _) cb] at e
  calc
    _ = ap (update (raw n c) b (states n c b)) s := congrArg (fun f => ap f s) e.symm
    _ = _ := eval (bodyFin _ _ _) h

/-- Read the payload of the record, ask it to record its own arguments,
then read the state in the header sent by its constant reader. -/
def unpack (n r x) :=
  let p := snd (snd (ap (ExactStep.call n r) x))
  let z := snd (snd (ap (ap p (code vv)) ExactStep.step))
  snd (fst (ap (ap z (code vv)) bot))

def recover (n r) := absD (unpack n r)
theorem unpackFin (n r) : Tags.Fin (unpack n r) := by
  have a := sndFin (sndFin (finAp (constFin (ExactStep.call n r)) finId))
  have f := sndFin (sndFin (finAp (finAp a (constFin (code vv))) (constFin ExactStep.step)))
  exact sndFin (fstFin (finAp (finAp f (constFin _)) (constFin _)))

theorem recoverClosed (n r) : Closed (recover n r) := by
  apply closedAbs (unpackFin _ _)
  intro x _
  unfold unpack snd fst Square.obs
  dsimp only
  repeat' apply closedAp
  exact closedRaw _ _

theorem sectionAt {n c r} (o : Ty.ok 0 n) (law : Algebra.Law n c r) (b)
    {s} (h : Closed s) :
    ap (recover n r) (ap (states n c b) s) = s := by
  rw [recover,eval (unpackFin _ _) (closedAp (closed _ _ _) _),unpack,atState _ _ _ h]
  rw [payload,ExactStep.equation o law (closedRequest _ _ _),ExactStep.output,ExactStep.record,
    right,right,CarrierAmplification.run _ _ _ _ ExactStep.closedStep,
    CarrierAmplification.invoke,ExactStep.run (show Closed (code b) from Tags.cp _)
      (actClosed _) cb (CarrierAmplification.copyClosed (headerClosed h)),
    ExactStep.record,right,right,copyAt _ _ cb,header,left,right]

end F17.RuleTests
