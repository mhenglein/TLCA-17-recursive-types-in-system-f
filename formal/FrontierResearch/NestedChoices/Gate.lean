import FrontierResearch.NestedChoices.Readers

/-! One auxiliary input is accepted at every predicate and
makes the all-pairs comparison succeed for the two clauses. -/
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

noncomputable def aux := need 0
  (use (use y y) (use (omitArg (need 3 y)) (omitArg y)))

theorem auxPass (L : Fields) (p U i) : query L p U i aux := by
  unfold query aux need require allT
  rw [forest.ty.left,forest.ty.right]
  intro Z A o f
  have e : A = base := ChoiceUnions.atOne 0 o f
  subst A
  rw [useAt]
  intro j _ b
  rw [useAt] at b ⊢
  intro k m c
  rw [arr,omitArg,skip,forest.tm.right]
  intro l r _
  cases l with
  | none =>
    rw [arr,omitArg,skip,forest.tm.left,forest.tm.right] at c
    exact False.elim (c none r (fitsEmpty _))
  | some t => exact b _ (chain m r) (fun _ => trivial)

noncomputable def clause (z : Nat) := forest.tm.code (single (hit z) + single aux) y
noncomputable def observe := require forest 0 (forest.tm.code
  (single (clause 1) + single (clause 2)) y)

theorem clausePass (L : Fields) (p U i z) :
    arr forest (query L p U) U i (clause z) ↔
      ∀ j, reaches i j → query L p U j (hit z) → U j y := by
  unfold arr clause
  rw [forest.tm.left,forest.tm.right]
  constructor
  · intro h j k u
    apply h j k
    apply (fitsMembers _ _).mpr
    intro x m
    rcases among.mp m with rfl|rfl
    · exact u
    exact auxPass L p U j
  exact fun h j k u => h _ k ((fitsMembers _ _).mp u _ (among.mpr (.inl rfl)))

theorem observeAt (L : Fields) (p) :
    reader L p none observe ↔ ∀ U, persistent U →
      (∀ j, query L p U j (hit 1) → U j y) →
      (∀ j, query L p U j (hit 2) → U j y) → U none y := by
  rw [reader,observe,require,allT,forest.ty.left,forest.ty.right]
  constructor
  · intro h U a v w
    have k := h _ _ ((policy p).all _ a) (fitsEmpty _)
    dsimp only at k
    rw [arr,forest.tm.left,forest.tm.right] at k
    apply k _ (here _)
    apply (fitsMembers _ _).mpr
    intro x l
    rcases among.mp l with rfl|rfl <;> rw [clausePass]
    · exact fun j _ => v j
    exact fun j _ => w j
  intro h Z U a _
  rw [arr,forest.tm.left,forest.tm.right]
  intro j _ b
  have l := (clausePass _ _ _ _ _).mp ((fitsMembers _ _).mp b _ (among.mpr (.inl rfl)))
  have r := (clausePass _ _ _ _ _).mp ((fitsMembers _ _).mp b _ (among.mpr (.inr rfl)))
  cases j with
  | none => exact h U a.1 (fun i => l i (below _)) (fun i => r i (below _))
  | some t => exact l _ (here _) (hitTip _ _ _ _ _ (.inl rfl))

theorem auxFalse : validAt 0 aux := by
  unfold validAt aux need require use ask omitArg skip
  rw [(oneLabel 0).poly,onSingles,(oneLabel 0).arrow,onSingles,
    (oneLabel 0).arrow,onSingles,(oneLabel 0).arrow,onSingles,
    (oneLabel 0).arrow,(oneLabel 0).poly,onSingles,(oneLabel 0).arrow]
  intro h
  have a : (oneLabel 0).term y y → (oneLabel 0).term y y := id
  have b : ¬ (oneLabel 0).label 3 3 := fun x => (show (3 : Nat) ≠ 0 by decide) x.1
  exact PairedTraces.rejectsLeaf 0 0 _ (h ⟨rfl,rfl⟩ a
    (fun _ u => False.elim (b u)) (nilLeft _ _))

theorem protectedObs : validAt 0 observe := by
  have a (i j) : (oneLabel 0).term (clause i) (clause j) := by
    unfold clause
    rw [(oneLabel 0).arrow,square]
    exact fun u => False.elim (auxFalse u.2.2.2)
  unfold validAt observe require
  rw [(oneLabel 0).poly,(oneLabel 0).arrow,square]
  exact fun h => PairedTraces.rejectsLeaf 0 0 _ (h (nilLeft _ _) ⟨a _ _,a _ _,a _ _,a _ _⟩)

end F17.NestedChoices
