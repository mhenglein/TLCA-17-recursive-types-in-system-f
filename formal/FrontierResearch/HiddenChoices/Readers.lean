import FrontierResearch.HiddenChoices.Policy

/-! The whole reader can be an argument of a tested operation.
Keep the actual main and guard functions on all inputs, even
ones that will never be supplied to a passing reader. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Tags (bot cb cp ap closedAp)
open Diagonal (code)
open PositiveRequests (dispatch atCode)

theorem sameAct {f g x y} (a : agrees f g) (b : agrees x y) :
    agrees (act f x) (act g y) :=
  by simp only [agrees,act,a.1,a.2,b.1,b.2,and_self]

theorem sameRow (x) : agrees x x := ⟨rfl,rfl⟩

variable {W : Policy} {p : Row} {s u t : Palette} {i : Ty}

theorem pickOne (h : finite W) (c : good p) (v : reads W (V s u) p)
    (t : Palette) (i) :
    ∃ g, good g ∧ agrees (act p (diag (code i))) g ∧
      (i ∈ labels → related top g t u) := by
  have z : good (act p (diag (code i))) := fun j => closedAp (c j) _
  by_cases b : i ∈ labels
  · have e : related top (act p (diag (code i))) s u :=
      v _ (legal b) _ (h.2 _ b)
    obtain ⟨g,a,l,r⟩ := replaceAt z (smallSet topBound e) (by decide) t
    exact ⟨g,a,l,fun _ => r⟩
  exact ⟨_,z,sameRow _,fun k => False.elim (b k)⟩

open Classical in
theorem shiftReader (h : finite W) (c : good p) (v : reads W (V s u) p) (t) :
    ∃ g, good g ∧ agrees p g ∧ reads W (V t u) g := by
  have pick := pickOne h c v t
  let g := fun i => (pick i).choose
  have spec (i) : good (g i) ∧ agrees (act p (diag (code i))) (g i) ∧
      (i ∈ labels → related top (g i) t u) := (pick i).choose_spec
  let y : Row := fun j => if j = .main ∨ j = guard then p j else dispatch (fun i => g i j)
  refine ⟨y,?_,?_,?_⟩
  · intro j; unfold y; split
    · exact c _
    exact PositiveRequests.closed fun i => (spec i).1 _
  · simp [agrees,y]
  intro i o q a x b _
  have e : act y (diag (code i)) = g i := by
    funext j; by_cases k : j = .main ∨ j = guard
    · simp only [act,y,if_pos k,diag]
      rcases k with rfl|rfl
      · exact (spec i).2.1.1
      exact (spec i).2.1.2
    simp only [act,y,if_neg k,diag,atCode]
  rw [supply,e]
  exact (spec i).2.2 (h.1 i q a) x b trivial

theorem shiftInput {x} (v : Accepts s u x) (c : good x) (t) :
    ∃ y, good y ∧ agrees x y ∧ Accepts t u y := by
  let f := constant x
  have g : good f := goodConst c
  have r : related top f s u := by
    intro y a _
    rw [show f = constant x from rfl,value _ a]; exact v
  obtain ⟨y,a,b,w⟩ := replaceAt g (smallSet topBound r) (by decide) t
  have e := sameAct b (sameRow (diag bot))
  rw [show f = constant x from rfl,value _ goodBot] at e
  exact ⟨_,fun j => closedAp (a j) _,e,w _ goodBot trivial⟩

end F17.HiddenChoices
