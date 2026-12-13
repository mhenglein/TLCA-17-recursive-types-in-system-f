import FrontierResearch.NegChoices.Boundary

/-! The new choices may sit under any odd number of domains.
The first off-spine positive occurrence fails the grammar and
also defeats unrestricted admission, by Boundary.concrete. -/
namespace F17.NegChoices.Control
open Arrays Boundary

def first : Path := .neg ⟨.poly .base, by simp [polar]⟩ .stop
def third : Path := .neg ⟨.arr (.arr (.poly .base) .base) .base, by simp [polar]⟩ .stop
def mixed : List Path := [first,third,.poly first]

theorem examples :
    family first 0 = G ∧ family third 0 = .arr double (.var 0) ∧
    family (.poly first) 0 = .all (.arr (.var 0)
      (.arr (.all (.arr (.var 0) (.var 2))) (.var 1))) ∧
    most mixed = 1 ∧
    ¬ polar false (.arr (.poly .base) .base) :=
  ⟨rfl,rfl,rfl,rfl,by simp [polar]⟩

theorem control :
    (∃ c r, Has 0 [] c (.arr (N mixed) (N mixed)) ∧
      Has 0 [] r (Interaction.recursion (N mixed) (.var 0))) ∧
    (∀ c r, Has 0 [] c (.arr (N mixed) (N mixed)) →
      Has 0 [] r (Interaction.recursion (N mixed) (.var 0)) →
      ¬ Algebra.Law (N mixed) c r) :=
  inhabited mixed

open Pure.Model in
/-- Application comparison would fail for arbitrary token sets. -/
theorem raw :
    ∃ f : D, (∀ y z, ¬ Tags.ap f y z) ∧ ¬ Rows.Below f Tags.bot ∧ ¬ Closed f := by
  let f : D := fun z => z = .ground
  have u : ∀ y z, ¬ Tags.ap f y z := by
    rintro y z ⟨_,e,_⟩
    cases e
  refine ⟨f,u,fun h => h .ground rfl,fun c => ?_⟩
  have x : f .ground := rfl
  rw [← Tags.eta c] at x
  exact u _ _ x

end F17.NegChoices.Control
