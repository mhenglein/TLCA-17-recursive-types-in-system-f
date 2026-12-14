import FrontierResearch.SimultaneousRetractions.Transport

/-! The whole first map at a bare request. The free type operands
are variables and survive the two-label marking. -/
namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (ap absD bot cb cp closedAbs closedAp eval constFin finAp absEq)
open Diagonal (code vv val coded base valid closedVal)
open LayerRecovery (appLam appGen)
open FiniteSpecialisation (a)
open Joins (identity ci)

def send (k : D) := val lift (coded (base vv)) (push k Stream.Raw.empty)
def supply (k : Row) : Row := fun j => send (k j)

theorem closedSend {k} (h : Closed k) : Closed (send k) :=
  closedVal _ (valid _) (Stream.Raw.valid.pushD h)
theorem goodSupply {k} (h : good k) : good (supply k) :=
  fun j => closedSend (h j)

theorem sendAt (k : D) (i) {y f g : D} (cy : Closed y) (cf : Closed f) (cg : Closed g) :
    ap (ap (ap (ap (send k) y) (code i)) f) g =
      ap (ap y (code i)) (moved k f g) := by
  rw [send,lift,appLam _ _ _ _ cy,appGen _ _ _ (show Closed (code i) from cp _),
    appLam _ _ _ _ cf,appLam _ _ _ _ cg]
  rfl

theorem supplyAt (k : Row) (i) {y f g : Row} (cy : good y) (cf : good f) (cg : good g) :
    act (act (act (act (supply k) y) (diag (code i))) f) g =
      act (act y (diag (code i))) (change k f g) :=
  funext fun j => sendAt (k j) i (cy j) (cf j) (cg j)

def h := CarrierAmplification.request active identity bot
def tags (i) := push (code i) (coded (base vv))
def values (k) := push k (push h Stream.Raw.empty)
def handler (i k) := val (Finite.mark vv adapter) (tags i) (values k)

theorem closedH : Closed h := CarrierAmplification.closedRequest _ _ _
theorem closedHandler (i) {k} (v : Closed k) : Closed (handler i k) :=
  closedVal _ ((valid _).pushD (cp _)) ((Stream.Raw.valid.pushD closedH).pushD v)

def arg := Tm.lam a (.app (.app (family.liftTy 0) (.var 4)) (.app (.var 3) (.var 0)))
def mapAt (i k) := val (Finite.mark vv arg) (push (code active) (tags i))
  (push bot (push bot (push identity (values k))))

theorem supplied (i) {k} (v : Closed k) : mapAt i k = send k := by
  unfold mapAt arg send lift
  rw [Finite.mark,val,val]
  apply absEq
  intro x cx
  rw [Finite.mark,val,Finite.mark,val,Finite.mark,val,Finite.mark,val,Finite.mark,val,Finite.mark,val]
  change ap (ap (val (Finite.mark vv (family.liftTy 0)) _ _) k) (ap identity x) = _
  rw [Joins.identity,eval Tags.Boundary.finId cx]
  unfold family lift
  rw [Tm.liftTy,Finite.mark,appLam _ _ _ _ v,Tm.liftTy,Finite.mark,appLam _ _ _ _ cx]
  rfl

theorem handlerAt (i) {k} (v : Closed k) :
    ap (ap (ap (ap (handler i k) (code active)) identity) bot) bot =
      ap (ap (ap (ap k (code active)) (send k)) bot) bot := by
  rw [handler,adapter,Finite.mark,appGen _ _ _ (show Closed (code active) from cp _),
    Finite.mark,appLam _ _ _ _ ci,Finite.mark,appLam _ _ _ _ cb,Finite.mark,appLam _ _ _ _ cb]
  change ap (ap (ap (ap k (code active)) (mapAt i k)) bot) bot = _
  rw [supplied _ v]

theorem atRequest (i) {k} (v : good k) :
    act (act (encode encoder (query active)) (diag (code i))) k =
      run k active (supply k) (diag bot) (diag bot) := by
  funext j
  have t : Closed (code i) := cp _
  change ap (ap (ap (StagedRequests.program encoder) h) (code i)) (k j) = _
  rw [StagedRequests.program,Diagonal.raw,encoder,Finite.mark,appLam _ _ _ _ closedH,
    Finite.mark,appGen _ _ _ t,Finite.mark,appLam _ _ _ _ (v j)]
  change ap (ap h (code i)) (handler i (k j)) = _
  rw [h,CarrierAmplification.run _ _ _ _ (closedHandler i (v j)),
    CarrierAmplification.invoke,handlerAt i (v j)]
  rfl

end F17.SimultaneousRetractions
