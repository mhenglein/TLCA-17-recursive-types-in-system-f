import FrontierResearch.NestedChoices.Challenge

/-! An independent test of the actual reader carrier shapes.
Their L field is skipped. The two maps impose coincidence of
a predicate with a free choice, across all tips. -/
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
abbrev Fields := Pair → Mark → Mark → Mark

def query (L : Fields) (p : Pair) (U : Mark) :=
  allT (policy p) fun A =>
    arr forest (arr forest A U) (arr forest (arr forest U A) (arr forest (L p U A) U))

def reader (L : Fields) (p : Pair) :=
  allT (policy p) fun U => arr forest (arr forest (query L p U) U) U

open FiniteSpecialisation in
theorem jointTest (p) :
    test (policy p) Joint.N = reader
      (fun m P X => interp (policy m) (Joint.L FiniteSpecialisation.a) (front X (front P (init forest)))) p := rfl

open FiniteSpecialisation in
theorem binaryTest (p) :
    test (policy p) Binary.N = reader
      (fun m P X => interp (policy m) (Binary.L FiniteSpecialisation.a) (front X (front P (init forest)))) p := rfl

noncomputable def hit (i : Nat) := need i
  (forest.tm.code (single (use y y) + single (use ChoiceUnions.d ChoiceUnions.d))
    (use (use ChoiceUnions.d ChoiceUnions.d) (omitArg y)))

def matchesAt (U A : Mark) (i : World) :=
  (∀ j, reaches i j → A j y → U j y) ∧
  (∀ j, reaches i j → (A j ChoiceUnions.d ↔ U j ChoiceUnions.d))


theorem readingHit (L : Fields) (p U i z) :
    query L p U i (hit z) ↔ ∀ A, persistent A → options p z A →
      ∀ j, reaches i j → matchesAt U A j → U j y := by
  unfold query hit need require allT
  rw [forest.ty.left,forest.ty.right]
  constructor
  · intro h A o e j r k
    have v := h _ _ (choose o e) (atLabel z)
    dsimp only at v
    rw [arr,forest.tm.left,forest.tm.right] at v
    have w := v j r ((fitsMembers _ _).mpr (by
      intro x l
      rcases among.mp l with rfl|rfl <;> rw [useAt]
      · exact k.1
      exact fun t c => (k.2 t c).mp))
    rw [useAt] at w
    have a := w j (here _) ((useAt _ _ _ _ _).mpr (fun t c => (k.2 t c).mpr))
    rw [arr,omitArg,skip,forest.tm.left,forest.tm.right] at a
    exact a _ (here _) (fitsEmpty _)
  intro h Z A o e
  rw [arr,forest.tm.left,forest.tm.right]
  intro j m f
  rw [useAt]
  intro k n r
  rw [arr,omitArg,skip,forest.tm.right]
  intro l g _
  apply h A o.1 (ChoiceUnions.atOne _ o e) l (chain m (chain n g))
  have u := (fitsMembers _ _).mp f _ (among.mpr (.inl rfl))
  have v := (fitsMembers _ _).mp f _ (among.mpr (.inr rfl))
  rw [useAt] at u v r
  exact ⟨fun t b => u t (chain n (chain g b)),
    fun t b => ⟨v t (chain n (chain g b)),r t (chain g b)⟩⟩

theorem hitTip (L : Fields) (p U i z) (v : z = 1 ∨ z = 2) :
    query L p U (some i) (hit z) := by
  rw [readingHit]
  intro A o e j b k
  rw [last b] at k ⊢
  apply k.1 _ (here _)
  rcases v with rfl|rfl <;> simp only [options] at e <;> rcases e with a|⟨s,_,rfl⟩
  · exact o (below _) _ a
  · exact markedY _ i
  · exact o (below _) _ a
  exact markedY _ i

end F17.NestedChoices
