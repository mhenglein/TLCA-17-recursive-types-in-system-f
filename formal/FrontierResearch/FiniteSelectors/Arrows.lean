import FrontierResearch.FiniteSelectors.Spine

/-! Iterate the one-arrow lemma from #52. Each extra input uses the
same cut, at the same depth. Zero arguments still cut the output. -/
namespace F17.FiniteSelectors
open Pure.Model
open MixedSelectors (Cut wrap Preserves Below Grows Ground Recovers
  finWrap evalWrap wrapClosed wrapBelow wrapGrows wrapGround wrapRecovers)

def arrows : Nat → Cut → Cut
  | 0, g => g
  | s+1, g => wrap g (arrows s g)

theorem finArrows {g} (p : Tags.Fin g) (s) : Tags.Fin (arrows s g) := by
  induction s with
  | zero => exact p
  | succ _ h => exact finWrap h

theorem evalArrows {g} (p : Tags.Fin g) (f) {xs} (c : inputs Closed xs) :
    run (arrows xs.length g f) xs = g (run f (xs.map g)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,arrows,run,List.map_cons,
      evalWrap p (finArrows p _) _ (c x (by simp))]
    exact ih _ (fun y m => c y (List.mem_cons_of_mem _ m))

theorem arrowsClosed {g} (p : Tags.Fin g) (u : Preserves g) (s) : Preserves (arrows s g) := by
  induction s with
  | zero => exact u
  | succ _ h => exact wrapClosed p (finArrows p _) h

theorem arrowsBelow {g} (u : Below g) (s) : Below (arrows s g) := by
  induction s with
  | zero => exact u
  | succ _ h => exact wrapBelow u h

theorem arrowsGrows {g g'} (u : Grows g g') (p : Tags.Fin g') (s) :
    Grows (arrows s g) (arrows s g') := by
  induction s with
  | zero => exact u
  | succ _ h => exact wrapGrows u h (finArrows p _)

theorem arrowsGround {g} (u : Ground g) (s) : Ground (arrows s g) := by
  induction s with
  | zero => exact u
  | succ _ h => exact wrapGround h

theorem arrowsRecovers {g n} (u : Recovers n g) (s) : Recovers n (arrows s g) := by
  induction s with
  | zero => exact u
  | succ _ h => exact wrapRecovers u h

end F17.FiniteSelectors
