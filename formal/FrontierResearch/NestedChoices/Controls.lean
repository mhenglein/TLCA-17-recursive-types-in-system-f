import FrontierResearch.NestedChoices.Coincidence

/-! For Joint and Binary the input itself admits records.
Monotonicity in the fold predicate really fails in both. -/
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

variable {p : Pair} {U A : Mark}


theorem jointBlock : Block 0 true (FiniteSpecialisation.Joint.Q a) := by
  have r (n) : Block n true (FiniteSpecialisation.Joint.P a) := .reader (.var (k := 0))
  have k : Block 1 false (FiniteSpecialisation.Joint.K a) :=
    .neg (.arr (.arr .var .var) (.arr (r 2) .var))
  have l : Block 1 false (FiniteSpecialisation.Joint.L a) :=
    .arr (r 1) (.arr (.arr k .var) .var)
  exact .pos (.arr (.arr .var .var) (.arr (.arr .var .var) (.arr l .var)))

theorem binaryBlock : Block 0 true (FiniteSpecialisation.Binary.Q a) := by
  have r (n) : Block n true (FiniteSpecialisation.Binary.F a) :=
    .arr (.neg (.arr .var (.arr .var .var))) .var
  have k : Block 1 false (FiniteSpecialisation.Binary.K a) :=
    .neg (.arr (.arr .var .var) (.arr (r 2) .var))
  have l : Block 1 false (FiniteSpecialisation.Binary.L a) :=
    .arr (r 1) (.arr (.arr k .var) .var)
  exact .pos (.arr (.arr .var .var) (.arr (.arr .var .var) (.arr l .var)))

theorem violates (b : Block 0 true t)
    (h : ∀ p, test (policy (swap p)) (church t) none observe ↔ separate p) :
    ¬ increasing t := by
  intro o
  let f := inputs o
  have m : manageable f := fun P _ => sufficient (sound b) (front P (init forest))
  have k : forest.ty.arg observe = 0 := forest.ty.left _ _
  obtain ⟨c,v⟩ := moves f m (forest.ty.result observe)
  apply unstable h
  exact ⟨c,fun p q e w => (freeChoice f observe k _).mpr
    (v p q e ((freeChoice f observe k _).mp w))⟩

theorem bothFail :
    ¬ increasing (FiniteSpecialisation.Joint.Q a) ∧
    ¬ increasing (FiniteSpecialisation.Binary.Q a) :=
  ⟨violates jointBlock (fun p => (packages p).1),violates binaryBlock (fun p => (packages p).2)⟩

end F17.NestedChoices
