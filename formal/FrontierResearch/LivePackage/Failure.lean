import FrontierResearch.LivePackage.AtMap

namespace F17.FiniteSpecialisation.Joint.Live
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open Joins (identity ci)
open Growth (union unionFin)
open OpenQueries (keyTy point pointClosed pointOk idAt bounds merge above noLoop noSignal
  good combine visit scan visits finVisit finScan closedVisit closedScan outer inner typesA typesB va vb tagN)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def body := pack a (Tm.app (Tm.var 2) (Tm.app (Tm.app (Tm.var 0) keep) (Probes.field view)))
def offer (xs l) := val body typesA (termsA xs l)
theorem closedOffer (xs l) : Closed (offer xs l) := closedVal _ va (ra xs l)

theorem mainCall (xs l) : run xs l w = total xs l (offer xs l) := by
  unfold run w ctor Probes.shell
  rw [BooleanPairing.Unsafe.startLam,
    val,eval (finVal _ (Tags.change _) (Tags.fixed _)) pointClosed,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedH xs l),val,val]
  exact applyH xs l (closedOffer xs l)

theorem iteratorField {xs l} (d : ∀ x ∈ xs, detectable l x) :
    ap (val (Probes.field view) typesB (termsB xs l)) (testK xs) =
      node (ap (pipe xs l) w) := by
  rw [Probes.field,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedK xs)]
  simp only [val,tagN]
  change ap (ap (ap (testK xs) (code N)) (pipe xs l)) bot = _
  rw [applyK xs (show Closed (code N) from cp _) (closedPipe xs l) cb]
  exact funext fun _ => propext ⟨And.right,fun h => ⟨triggers d,h⟩⟩

theorem topBranch {xs l} (d : ∀ x ∈ xs, detectable l x) :
    sub (node (ap (pipe xs l) w)) (visit (offer xs l) keyTy (testL xs)) := by
  rw [visit,offer,body,pack,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code keyTy) from pointClosed),
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedL xs),val,val,val,val,val]
  change sub _ (ap identity (ap (ap (testL xs) (val keep typesB (termsB xs l)))
    (val (Probes.field view) typesB (termsB xs l))))
  rw [idAt (closedAp (closedAp (closedL xs) _) _),
    applyL xs (closedVal _ vb (rb xs l)) (closedVal _ vb (rb xs l)),bothFields,iteratorField d]
  exact fun _ h => .inr h

theorem loop {xs l} (d : ∀ x ∈ xs, detectable l x) : sub (node (run xs l w)) (run xs l w) := by
  refine (OpenQueries.liftNode (retains xs l)).trans ?_
  rw [mainCall]
  exact fun t h => .inr (topBranch d t h)

theorem escapes {xs l W} (o : free W) (b : covers W xs)
    (g : good l) (d : ∀ x ∈ xs, detectable l x) : ¬ holds W N initial w := by
  intro p
  exact noLoop (p keyTy pointOk bounds (o _ pointOk (differs _).2 _) _ (closedH xs l)
    (passH o b (fun _ u => (d _ u).1) g)) (loop d)

end F17.FiniteSpecialisation.Joint.Live
