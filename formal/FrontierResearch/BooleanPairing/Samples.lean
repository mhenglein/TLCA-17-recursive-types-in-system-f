import FrontierResearch.BooleanPairing.Open

namespace F17.BooleanPairing
open Tm

def flat := lam B (var 1)
def fork (t : Ty) := lam B (choose t (var 0) (var 1) (var 1))

theorem inputs {n t} (h : Ty.ok n t) :
    Has n [t] flat (F t) ∧ Has n [t] (fork t) (F t) :=
  ⟨.lam okB (.var rfl),.lam okB (.app (a := t) (.app (a := t)
    (.inst (b := .arr (.var 0) (.arr (.var 0) (.var 0))) (.var rfl) h)
    (.var rfl)) (.var rfl))⟩

theorem samples (t : Ty) (i : Nat) (hi : i < 2) :
    Conv (app flat (bit i)) (app (fork t) (bit i)) := by
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.symm
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact Conv.beta _ _ _

/-- A raw probe is legitimate because Conv itself is raw. -/
theorem apart (t : Ty) : ¬ Conv flat (fork t) := by
  intro e
  let probe := gen (lam (.var 0) (lam (.var 0) (var 3)))
  apply Pure.Model.distinct
  suffices p : Conv (var 0) (var 1) from erase_conv p
  apply Conv.trans _ ((Conv.app e (Conv.refl (x := probe))).trans _)
  · exact (Conv.beta B (var 1) probe).symm
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  exact Conv.beta _ _ _

theorem noSampling {n t c d} (h : Embeds n (F t) t c d) :
    ¬ Conv (app c flat) (app c (fork t)) :=
  fun e => apart t ((h.atTerm flat).symm.trans ((Conv.app .refl e).trans (h.atTerm _)))

end F17.BooleanPairing
