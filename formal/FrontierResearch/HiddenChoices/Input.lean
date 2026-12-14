import FrontierResearch.HiddenChoices.Trigger

namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code)
open Tags (ap bot cb cp absD constFin eval closedAbs)
open Growth (letter)
open PositiveRequests (dispatch atCode atBot)
open Classical

def fill (r : Index) := dispatch (fun t => box t r.val)
def fixD (x : D) := absD fun _ => x
def entry (r : Index) : Row
  | .main => fill r
  | .flag i => if i = nil then fixD base else fill r
  | .bit _ => fixD wild

theorem fillGood (r) : Closed (fill r) := PositiveRequests.closed fun t => boxClosed t r.property
theorem fixedGood {x} (a : Closed x) : Closed (fixD x) := closedAbs (constFin _) fun _ _ => a

theorem entryGood (r) : good (entry r) := by
  intro i
  cases i with
  | main => exact fillGood _
  | flag =>
    simp only [entry]; split
    · exact fixedGood (boxClosed _ cb)
    exact fillGood _
  | bit => exact fixedGood (cp _)

@[simp] theorem entryGuard (r) : entry r guard = fixD base := by simp [guard,entry]
@[simp] theorem entryAux (r i) : entry r (aux i) = fill r := by simp [entry,aux,other]
theorem atFix (x) {y} (u : Closed y) : ap (fixD x) y = x := eval (constFin _) u

variable {s u : Palette} {r : Index} {x : Row}

theorem admitted (v : s r) : related hidden (entry r) s u := by
  intro y g k
  have b : act (entry r) y guard = base := by rw [act,entryGuard,atFix _ (g _)]
  refine ⟨fun _ => ?_,fun z => False.elim (doneSafe ((b.symm.trans z) ▸ baseline)),
    fun z => wrapSafe _ ((b.symm.trans z.1) ▸ baseline)⟩
  rcases k with rfl|⟨i,rfl⟩
  · exact ⟨by intro j; simp only [act,entryAux,diag,show entry r .main = fill r from rfl],
      Or.inl (atBot _)⟩
  · refine ⟨?_,Or.inr ⟨i,r,atCode (fun t => box t r.val) _,Or.inl ⟨atFix _ (g _),v⟩⟩⟩
    intro j; simp only [act,entryAux,edgeAux,show entry r .main = fill r from rfl,
      show edge i .main = code (tag i) from rfl]

def ask (x : Row) (r : Index) := invoke x (letter 2) gate (entry r) (diag bot)

theorem question (r) : ask handler r guard = done := by
  rw [ask,formula _ gateGood (entryGood _) goodBot,guard,reply,if_pos rfl]
  apply guardOn
  refine ⟨Ent.refl,?_,?_⟩
  · simpa [detects,act,guard,extra] using fires
  · rw [show entry r (.flag nil) = fixD base from entryGuard _,atFix _ cb]
    exact baseline

theorem answer (r i) : ask handler r (aux i) = result r.val := by
  rw [ask,formula _ gateGood (entryGood _) goodBot,entryAux,aux,reply,if_neg (other _)]
  exact hitAll fun j => atCode (fun t => box t r.val) (tag j)

theorem sameGuard (x r t) : ask x r guard = ask x t guard := by
  simp only [ask,invoke,act,entryGuard]

end F17.HiddenChoices
