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


noncomputable def matrix : PairedTraces.Reading forest forest :=
  PairedTraces.view (fun i j => (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)) (fun _ _ => False)

theorem noLeaf : ¬ matrix.term y y := fun h => (PairedTraces.leafLeft _ _ 0 _).mp h

theorem alternateHit (i j) (k : i = 1 ∨ i = 2) (l : j = 1 ∨ j = 2) :
    ¬ matrix.term (hit i) (hit j) := by
  have a (x z) : matrix.term (use (leaf x) (leaf x)) (use (leaf z) (leaf z)) := by
    unfold use ask
    rw [matrix.arrow,onSingles]
    exact id
  have b : matrix.label i j := ⟨k,l⟩
  unfold hit need require
  rw [matrix.poly,onSingles,matrix.arrow,square]
  intro h
  have r := h b ⟨a 0 0,a 0 1,a 1 0,a 1 1⟩
  unfold use omitArg at r
  rw [PairedTraces.askEq,PairedTraces.skipEq] at r
  exact noLeaf (r (a 1 1))

theorem noObservation (z e r) : ¬ trace forest e r (push z) observe := by
  have a (i j) (k : i = 1 ∨ i = 2) (l : j = 1 ∨ j = 2) : matrix.term (clause i) (clause j) := by
    unfold clause
    rw [matrix.arrow,square]
    exact fun v => False.elim (alternateHit i j k l v.1)
  intro h
  have b : matrix.term (push z) (push z) := by
    unfold push need require
    rw [matrix.poly,onSingles]
    have g : ¬ matrix.label 0 0 := by
      change ¬ ((0 = 1 ∨ 0 = 2) ∧ (0 = 1 ∨ 0 = 2))
      decide
    exact fun r => False.elim (g r)
  have k := (PairedTraces.compare matrix h h).mp b
  unfold observe require at k
  rw [matrix.poly,matrix.arrow,square] at k
  exact noLeaf (k (nilLeft _ _)
    ⟨a 1 1 (.inl rfl) (.inl rfl),a 1 2 (.inl rfl) (.inr rfl),
      a 2 1 (.inr rfl) (.inl rfl),a 2 2 (.inr rfl) (.inr rfl)⟩)

theorem direct (L : Fields) (p : Pair) (s) (b : p.1 s) :
    ∃ U V : Mark, persistent U ∧ persistent V ∧ fromHere none U V ∧
      query L p U none (hit 1) ∧ ¬ query L p V none (hit 1) := by
  refine ⟨fun _ _ => False,leftChoice s,fun _ _ e => e,markedOK _,fun _ _ _ e => False.elim e,?_,?_⟩
  · rw [readingHit]
    intro A o e j m k
    let i : Tip := (0,true)
    cases j with
    | none =>
      apply k.1 (some i) (below _)
      rcases e with h|⟨_,_,rfl⟩
      · exact o (below _) _ h
      exact markedY _ i
    | some t =>
      apply k.1 _ (here _)
      rcases e with h|⟨_,_,rfl⟩
      · exact o (below _) _ h
      exact markedY _ t
  intro h
  exact (readingHit _ _ _ _ _).mp h (leftChoice s) (markedOK _) (.inr ⟨s,b,rfl⟩)
    _ (here _) ⟨fun _ _ e => e,fun _ _ => Iff.rfl⟩

end F17.NestedChoices
