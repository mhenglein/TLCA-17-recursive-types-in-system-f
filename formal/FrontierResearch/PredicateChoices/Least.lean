import FrontierResearch.PredicateChoices.Packages

/-! The model with a raw least predicate meets the very same demand.
A positive test of a predicate only needs a universal test over its
supersets. -/
namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (Can ap extendAt initial closedAp)
open FiniteSpecialisation.Relative (a)
open MenuDiagonal.Raw (C cc decoder least env)

theorem supersets {F : Ty} (s : Instances.sign true 0 F) (W q σ x) :
    holds W F (extendAt 0 q σ) x ↔
      ∀ v : Can, (∀ y, q.holds y → v.holds y) → holds W F (extendAt 0 v σ) x :=
  ⟨fun t _ h => (vary h _ _ _ _).1 s t,fun t => t q (fun _ h => h)⟩

theorem preFixed (W F σ x) :
    (least W F σ).holds x ↔ ∀ q : Can, q.holds x ∨
      ∃ p, Closed p ∧ holds W F (extendAt 0 q σ) p ∧ ¬ q.holds (ap C p) := by
  constructor
  · intro t q
    by_cases z : q.holds x
    · exact Or.inl z
    right
    apply Classical.byContradiction
    intro bad
    exact z (t q fun p u b => Classical.byContradiction fun a => bad ⟨_,u,b,a⟩)
  intro t q h
  rcases t q with g | ⟨p,u,b,a⟩
  · exact g
  exact False.elim (a (h p u b))

theorem leastDemand {W d M} (w : exactLabels W d M) (u : ∀ q, W vv q) (m σ)
    (z : Value) :
    (least W (F m a) σ).holds (ap C (query d m z.1)) ↔ demand M m z := by
  have s := (positive m).2
  have t := universal w u m a z (env W (F m a) σ)
  have b := queryGood d m z.1
  constructor
  · intro h
    have v := MenuDiagonal.Raw.decode s W σ _ (closedAp cc _) h
    rw [MenuDiagonal.Raw.read b] at v
    exact t.mp v
  intro h
  exact MenuDiagonal.Raw.build s _ b (t.mpr h)

end F17.PredicateChoices
