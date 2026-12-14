import FrontierResearch.HiddenChoices.Input

/-! Local outputs of one open trial. The guard call is independent
of r. No graph is allowed to inspect the entire tuple of replies. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code)
open Tags (ap bot cb cp absD constFin eval closedAbs closedAp finAp)
open Tags.Boundary (finId)
open Growth (letter)
open PositiveRequests (dispatch atCode)
open Classical

noncomputable section

def index (i : Index) := if h : ∃ r, i = addr r then h.choose else nil
theorem recovers (r) : index (addr r) = r := by
  have h : ∃ t, addr r = addr t := ⟨r,rfl⟩
  rw [index,dif_pos h]; exact (distinct h.choose_spec).symm

def localCall (r : Index) (j : Slot) (x : D) :=
  ap (ap (ap (ap x (code (letter 2))) (gate j)) (entry r j)) bot

def emit (s : Palette) (x : D) : Slot → D
  | .main => bot
  | .bit i => paint s (index i)
  | .flag i => if i = nil then wrap (localCall nil guard x) else localCall (index i) (.flag i) x

def replyAt (s : Palette) (x : Row) : Row := fun j => emit s (x j) j
def trial (s : Palette) : Row := fun j => dispatch fun t =>
  if t = letter 1 then absD fun x => emit s x j else bot

theorem localFin (r j) : Tags.Fin (localCall r j) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem localGood (r j) {x} (v : Closed x) : Closed (localCall r j x) :=
  closedAp (closedAp (closedAp (closedAp v _) _) _) _

theorem emitFin (s j) : Tags.Fin (fun x => emit s x j) := by
  cases j with
  | flag i =>
    by_cases h : i = nil
    · simp only [emit,if_pos h]
      exact Halving.packFin (constFin _) (localFin _ _)
    simp only [emit,if_neg h]
    exact localFin _ _
  | _ => exact constFin _

theorem emitGood (s j) {x} (v : Closed x) : Closed (emit s x j) := by
  cases j with
  | main => exact cb
  | bit => simp only [emit,paint]; split <;> exact cp _
  | flag =>
    simp only [emit]; split
    · exact boxClosed _ (localGood _ _ v)
    exact localGood _ _ v

theorem trialGood (s) : good (trial s) := by
  intro j
  apply PositiveRequests.closed
  intro t; split
  · exact closedAbs (emitFin _ _) fun _ v => emitGood _ _ v
  exact cb

theorem runTrial (s i) {x} (v : good x) :
    act (act (trial s) (diag (code i))) x =
    if i = letter 1 then replyAt s x else diag bot := by
  funext j; simp only [act,diag,trial,atCode]
  split
  · exact eval (emitFin s j) (v j)
  exact Tags.apBot _

@[simp] theorem mainAt (s x) : replyAt s x .main = bot := rfl
theorem guardAt (s x r) : replyAt s x guard = wrap (ask x r guard) := by
  rw [sameGuard x r nil]
  simp only [replyAt,guard,emit,if_true]
  rfl

theorem bitAt (s x r) : replyAt s x (bit r) = paint s r := by
  simp only [replyAt,bit,emit,recovers]
theorem auxAt (s x r) : replyAt s x (aux r) = ask x r (aux r) := by
  simp only [replyAt,aux,emit,if_neg (other r),recovers]
  rfl

theorem harmless (s x) : cloud (replyAt s x) := ⟨rfl,_,guardAt _ _ nil⟩
theorem fullAlarm (s) : complete s (replyAt s handler) := by
  refine ⟨?_,bitAt _ _,fun r _ => ?_⟩
  · rw [guardAt _ _ nil,question]
  rw [auxAt,answer]

end
end F17.HiddenChoices
