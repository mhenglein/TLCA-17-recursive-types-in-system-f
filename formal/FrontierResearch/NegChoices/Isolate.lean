import FrontierResearch.NegChoices.Witness

/-! Choose one failure per copy, then test all chosen failures
with a single input. We need a common eventual bound, not one
bound for each fixed coordinate. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Tags (bot cb ap)
open Rows (Below)

structure Point (k : Lists) (s : Tree) (m : Nat) where
  i : Ty
  y : D
  closed : Closed y
  silent : ∀ z, ¬ look k s (m,some i) y z

def focus {k s} (u : ∀ m, Point k s m) : Row
  | (_,none) => bot
  | (m,some j) => if j = (u m).i then (u m).y else bot

theorem focusGood {k s} (u : ∀ m, Point k s m) : good (focus u) := by
  rintro ⟨m,_|j⟩
  · exact cb
  · simp only [focus]
    split
    · exact (u m).closed
    exact cb

theorem focusIsolated {k s} (u : ∀ m, Point k s m) :
    isolated (fun m => (u m).i) (focus u) :=
  ⟨fun _ => rfl,fun m i e => by rw [focus,if_neg e]⟩

theorem focusOff {k s} (u : ∀ m, Point k s m) (b) :
    limits b (answer k s (focus u)) := by
  refine always fun m i _ z => ?_
  simp only [answer,focus]
  split
  · next h => subst i; exact (u m).silent _
  rw [lookBot]
  exact fun v => v

theorem worstPoint (k : Lists) (s : Tree) (m) (p : Point k s m → Prop) :
    ∃ u, p u → ∀ v, p v := by
  by_cases e : ∀ u, p u
  · have h : ∀ z, ¬ look k s (m,some Diagonal.vv) bot z :=
      by rw [lookBot]; exact fun _ v => v
    exact ⟨⟨_,_,cb,h⟩,fun _ => e⟩
  obtain ⟨u,h⟩ := Classical.not_forall.mp e
  exact ⟨u,fun v => False.elim (h v)⟩

theorem arrowBound {k s t b f} (c : good f)
    (v : ∀ u : ∀ m, Point k s m, bounded k t b (act f (focus u))) :
    bounded k (.arr s t) b f := by
  let p := fun m (u : Point k s m) =>
    u.i ∉ b m → Below (ap (f (m,some u.i)) u.y) (peak k t (m,some u.i))
  let pick := fun m => worstPoint k s m (p m)
  let u := fun m => Classical.choose (pick m)
  refine (v u).imp fun m z i e => oneArrow (c _) ?_
  intro y h g
  have ok : p m (u m) := by
    intro b
    have w := z (u m).i b
    simpa only [act,focus,if_true] using w
  exact Classical.choose_spec (pick m) ok ⟨i,y,h,g⟩ e

end F17.NegChoices
