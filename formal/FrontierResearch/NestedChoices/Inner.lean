import FrontierResearch.NestedChoices.Spine

/-! A closed copy of J underneath a continuation can retain
every J test, including the previously decisive one. -/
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

noncomputable def blank := require forest 0 (omitArg (omitArg (omitArg (need 3 y))))
noncomputable def taut := need 0 (use blank y)
noncomputable def extra := require forest 0 (use (use taut y) y)
noncomputable def two (z : Node) := forest.tm.code (single z + single extra) y
noncomputable def inner (z : Node) := require forest 0 (use (two z) y)

theorem passes (p : Pair) (U : Mark) : layer (policy p) U none taut := by
  rw [layer,taut,look]
  intro A _ o
  change A = base at o
  subst A
  unfold base
  rw [rootFalse,handler,allT,blank,require,forest.ty.left,forest.ty.right]
  intro h
  have k := h _ _ ((policy p).all _ (markedOK fun _ => True)) (fitsEmpty _)
  unfold omitArg skip at k
  simp only [arr,forest,TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right] at k
  exact k _ (here _) (fitsEmpty _) _ (here _) (fitsEmpty _) _ (here _) (fitsEmpty _)

theorem paid (p : Pair) (i) : test (policy p) Jty i extra := by
  rw [unfoldJ,extra,require]
  intro L P _ _
  rw [forest.ty.right,useAt]
  intro j _ h
  rw [useAt] at h
  exact h _ (here _) (layerLater _ _ (below j) _ (passes p P))

theorem expandedW (p : Pair) (t) : test (policy p) (W t) = allT (policy p)
    (fun A => arr forest (arr forest (test (policy p) t) A) A) := by
  unfold test W
  simp only [interp,weak]
  rfl

theorem twoTest (p : Pair) (i) (P : Mark) (z) :
    arr forest (test (policy p) Jty) P i (two z) ↔
      ∀ j, reaches i j → test (policy p) Jty j z → P j y := by
  unfold arr two
  rw [forest.tm.left,forest.tm.right]
  constructor
  · intro h j k u
    apply h j k
    apply (fitsMembers _ _).mpr
    intro x m
    rcases among.mp m with rfl|rfl
    · exact u
    exact paid p j
  exact fun h j k u => h _ k ((fitsMembers _ _).mp u _ (among.mpr (.inl rfl)))

theorem retained (p : Pair) (i z) :
    test (policy p) (W Jty) i (inner z) ↔ test (policy p) Jty i z := by
  rw [expandedW,inner,require,allT,forest.ty.left,forest.ty.right]
  constructor
  · intro h
    let U : Mark := fun j _ => test (policy p) Jty j z
    have v : persistent U := fun r _ => later (policy p) Jty (initOK forest) r z
    have e := h _ _ ((policy p).all U v) (fitsEmpty _)
    rw [useAt] at e
    exact e _ (here _) ((twoTest _ _ _ _).mpr fun _ _ x => x)
  intro h _ P _ _
  rw [useAt]
  intro j r u
  exact (twoTest _ _ _ _).mp u _ (here _) (later (policy p) Jty (initOK forest) r _ h)


theorem validExtra : validAt 0 extra := by
  have a : (oneLabel 0).term blank blank := by
    unfold blank omitArg skip need require
    rw [(oneLabel 0).poly,(oneLabel 0).arrow,(oneLabel 0).arrow,
      (oneLabel 0).arrow,(oneLabel 0).poly,onSingles]
    exact fun _ _ _ _ h => False.elim ((show (3:Nat) ≠ 0 by decide) h.1)
  have k : validAt 0 taut := by
    unfold validAt taut need require use ask
    rw [(oneLabel 0).poly,onSingles,(oneLabel 0).arrow,onSingles]
    exact fun h => PairedTraces.rejectsLeaf 0 0 _ (h ⟨rfl,rfl⟩ a)
  unfold validAt extra require use ask
  rw [(oneLabel 0).poly,(oneLabel 0).arrow,onSingles,(oneLabel 0).arrow,onSingles]
  exact fun h => PairedTraces.rejectsLeaf 0 0 _ (h (nilLeft _ _) (fun u => False.elim (k u)))

theorem validInner (z) : validAt 0 (inner z) := by
  unfold validAt inner require use ask two
  rw [(oneLabel 0).poly,(oneLabel 0).arrow,onSingles,(oneLabel 0).arrow,square]
  exact fun h => PairedTraces.rejectsLeaf 0 0 _ (h (nilLeft _ _)
    (fun u => False.elim (validExtra u.2.2.2)))

theorem escape : ∃ z, validAt 0 z ∧ restricted z ∧ distinguishes (W Jty) z := by
  refine ⟨inner child,validInner child,?_,fun p => (retained p _ _).trans (lower p)⟩
  exact fun _ m => (PairedTraces.chosen 0 (PairedTraces.descend 0 (validInner child) m)).1

end F17.NestedChoices
