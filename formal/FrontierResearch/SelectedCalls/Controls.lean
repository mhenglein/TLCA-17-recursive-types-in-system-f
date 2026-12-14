import FrontierResearch.SelectedCalls.Fresh

namespace F17.SelectedCalls
open Tm FiniteSpecialisation
open FiniteSpecialisation.Joint (N)

/-- A diagonal selector, and a selector with free Z,z. -/
def diagonal := gen (lam (P a) (app (inst (var 0) (P a)) (var 0)))
def fixed := gen (lam (P a) (app (inst (var 0) (.var 1)) (var 1)))

/-- On a *constructed constant* payload a selected child can be x.
    The statement for a fresh payload cannot be specialized backwards. -/
def constantInput := app (F17.K N) (var 0)
def diagonalInput := child diagonal N (var 0)
def fixedInput := child fixed N (var 1)

set_option maxRecDepth 8192

theorem selectors : Has 0 [] diagonal Sel ∧ Has 1 [a] fixed Sel ∧
    Has 0 [P N] diagonalInput N ∧ Conv diagonalInput (app (inst (var 0) (P N)) (var 0)) ∧
    Has 1 [a,P N] fixedInput N ∧ Conv fixedInput (app (inst (var 1) a) (var 0)) ∧
    Has 0 [N] (child diagonal N constantInput) N ∧
    Conv (child diagonal N constantInput) (var 0) :=
  ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl, (Check.norm 6 diagonalInput).property,
   Check.sound rfl, (Check.norm 6 fixedInput).property, Check.sound rfl,
   (Check.norm 8 (child diagonal N constantInput)).property⟩

end F17.SelectedCalls
