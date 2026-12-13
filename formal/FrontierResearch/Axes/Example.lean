import FrontierResearch.Axes.Programs
import FrontierResearch.Markers.Example
import FrontierResearch.Scott.Predecessor

/-! Exchanging two type arguments is invertible. In contrast one can
embed a type with two leading binders into one with a single spine binder. -/
namespace F17.Axes.Example
open Tm Markers.Example Scott
open Tags (count)

def other := Ty.all (.all (.arr (.var 0) (.var 0)))
def swap (a : Ty) := lam a (gen (gen (inst (inst (var 0) (.var 0)) (.var 1))))

theorem swaps (a b) : LeftInv (swap b) (swap a) := by
  unfold LeftInv swap
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.etaTy (inst (var 0) (.var 0)))
  apply Conv.gen
  apply Conv.trans (Conv.inst _ (Conv.inst _ (Conv.beta _ _ _)))
  apply Conv.trans (Conv.inst _ (Conv.betaTy _ _))
  exact Conv.betaTy _ _

theorem vacOK : Ty.ok 0 vacuous := by simp [vacuous,Ty.ok]
theorem otherOK : Ty.ok 0 other := by simp [other,Ty.ok]

theorem exchange : Embeds 0 vacuous other (swap vacuous) (swap other) ∧
    LeftInv (swap vacuous) (swap other) := by
  have a : Ty.ok 2 (.var 0) := by simp [Ty.ok]
  have b : Ty.ok 2 (.var 1) := by simp [Ty.ok]
  have s : Has 2 [vacuous] (inst (inst (var 0) (.var 0)) (.var 1))
      (.arr (.var 0) (.var 0)) :=
    .inst (.inst (Has.var (Γ := [vacuous]) (a := vacuous) rfl) a) b
  have t : Has 2 [other] (inst (inst (var 0) (.var 0)) (.var 1))
      (.arr (.var 1) (.var 1)) :=
    .inst (.inst (Has.var (Γ := [other]) (a := other) rfl) a) b
  exact ⟨⟨vacOK,otherOK,.lam vacOK (.gen (.gen s)),.lam otherOK (.gen (.gen t)),swaps _ _⟩,
    swaps _ _⟩

def z := gen (gen (lam (.var 1) (var 0)))

theorem strict : Embeds 0 vacuous (G vacuous) (inSucc vacuous) (project vacuous z) ∧
    count vacuous = 2 ∧ count (G vacuous) = 1 ∧
    ¬ Moves vacuous (act (inSucc vacuous)) :=
  ⟨Scott.reverse vacOK useVac.1,rfl,rfl,loses (Scott.reverse vacOK useVac.1) (by decide)⟩

theorem boundaries :
    Pass vacuous (E 1) ∧ ¬ Pass vacuous (E 2) ∧ ¬ Pass vacuous (E 3) ∧
    Pass (.arr (G vacuous) other) (E 2) ∧ ¬ Pass (.arr (G vacuous) other) (E 0) := by
  simp [detects,vacuous,other,binder]

end F17.Axes.Example
