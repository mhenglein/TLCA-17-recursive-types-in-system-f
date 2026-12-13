import FrontierResearch.Continuation.Setup

/-! The answer with the greatest callback is nonempty at both tags.
Both case laws enter through Raw.live. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Tags (ap bot cb codes closedAp)
open Positions (big bigClosed bigAp bit)

def against (i : Nat) : Positions.Policy Bool where
  left := Positions.codeAt
  right := fun b => if b then codes.get i else bot
  allow := fun _ _ => True
  validLeft := Positions.validCode
  validRight b := by cases b; exact cb; exact codes.valid _
  defaultTag _ := ⟨false,trivial,rfl,rfl⟩

variable {m z s h} (q : Case (wrap m) (wrap m) z s h)
include q

theorem start (i) : ap (slice (step s bot) i) big ≠ bot := by
  intro e
  have r := Positions.run q.step (against i) bot bot cb cb (Positions.bottom _ _ _)
    true bit trivial
  have a : bit.rel (ap (ap (step s bot) big) big) (ap (slice (step s bot) i) big) := by
    apply r big big bigClosed bigClosed
    intro _ _ _ _ _
    change bit.rel (ap big _) (ap big _)
    rw [bigAp,bigAp]
    exact Iff.rfl
  exact Raw.live q (Positions.detect (stepClosed _ _)
    (Positions.detect (closedAp (stepClosed _ _) _) (a.mpr e)))

theorem response (x i) : ap (slice (step s x) i) big ≠ bot := by
  intro empty
  have c : ∀ a, step s bot a → step s x a :=
    fun _ ⟨l,f,k⟩ => ⟨l,f,fun t e => False.elim (k t e)⟩
  exact start q i (Markers.mono c [codes.get i,big] empty)

end F17.Continuation
