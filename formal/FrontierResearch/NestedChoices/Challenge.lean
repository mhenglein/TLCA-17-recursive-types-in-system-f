import FrontierResearch.NestedChoices.Inner
import FrontierResearch.NestedChoices.Towers

/-! The escape in Inner responds to all the tests of the
named family. A second relation still prohibits that trace. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}
open TraceRelabeling (require skip ask)
open PairedTraces (validAt oneLabel nilLeft onSingles among square)

noncomputable def alternate : PairedTraces.Reading forest forest :=
  PairedTraces.view (fun i j => (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2)) (fun _ _ => False)

theorem alternateLeaf : ¬ alternate.term y y :=
  fun h => (PairedTraces.leafLeft _ _ 0 _).mp h

theorem alternateGuard (z) : alternate.term (push z) (push z) := by
  unfold push need require
  rw [alternate.poly,onSingles]
  intro h
  have k : ¬ alternate.label 0 0 := by
    change ¬ ((0 = 1 ∧ 0 = 1) ∨ (0 = 2 ∧ 0 = 2))
    decide
  exact False.elim (k h)

theorem alternateChild : ¬ alternate.term child child := by
  have h : alternate.term question question := by
    unfold question need require
    rw [alternate.poly,onSingles]
    intro g
    have k : ¬ alternate.label 3 3 := by
      change ¬ ((3 = 1 ∧ 3 = 1) ∨ (3 = 2 ∧ 3 = 2))
      decide
    exact False.elim (k g)
  have k : ¬ alternate.term input input := by
    unfold input need require use ask
    rw [alternate.poly,onSingles,alternate.arrow,onSingles]
    exact fun v => alternateLeaf (v (Or.inr ⟨rfl,rfl⟩) h)
  unfold child fold need require use ask
  rw [alternate.poly,onSingles,alternate.arrow,onSingles,alternate.arrow,onSingles]
  exact fun v => alternateLeaf (v (Or.inl ⟨rfl,rfl⟩) (fun w => False.elim (k w)))

theorem rejected (z e r) : ¬ trace forest e r (push z) (inner child) := by
  intro h
  have k := (PairedTraces.compare alternate h h).mp (alternateGuard z)
  unfold inner require use ask two at k
  rw [alternate.poly,alternate.arrow,onSingles,alternate.arrow,square] at k
  exact alternateLeaf (k (nilLeft _ _) (fun u => False.elim (alternateChild u.1)))

end F17.NestedChoices
