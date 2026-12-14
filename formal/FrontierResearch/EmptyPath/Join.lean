import FrontierResearch.EmptyPath.Probe

/-! The binary disjunction lives in F itself. A split must
therefore realize this test at every candidate, before copying
it to an empty result path. -/
namespace F17.EmptyPath
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W)
open PairedTraces (nilLeft onSingles Down)

variable {t : Ty} {w : Web}
open scoped ChargedTests
open ChargedTests (rigid guarded market freeRates)


noncomputable def arm (x) := omitArg (use x y)
noncomputable def fork (x z) := need 0
  (forest.tm.code (single (arm x) + single (arm z)) y)

def separates (t : Ty) (z : Node) :=
  (∀ i, i < 2 → test (mode (fixed i false)) t none z) ∧ ¬ test (mode both) t none z

theorem fitsTwo (P : Node → Prop) (a b) :
    fits P (single a + single b) ↔ P a ∧ P b := by
  rw [fitsMembers]
  simp [PairedTraces.among,or_imp,forall_and]

theorem eitherArm (p t x z) :
    test (mode p) (F t) none (fork x z) ↔
    test (mode p) t none x ∨ test (mode p) t none z := by
  let U := test (mode p) t
  let B := fun A => arr forest (arr forest (layer (mode p) A) (arr forest U A)) A
  have e : test (mode p) (F t) = allT (mode p) B := by
    unfold test F B U
    simp only [interp,weak,unfoldT]
    rfl
  have s (b) : arr forest (layer (mode p) base) (arr forest U base) none (arm b)
      ↔ ¬ U none b := by
    unfold arm base
    rw [skippedAt _ _ _ (show persistent (arr forest U (marked fun _ => True))
      from fun e _ f j r => f j (chain e r)),rootFalse]
  rw [e,fork,readAt]
  have v : B base none (forest.tm.code (single (arm x) + single (arm z)) y) ↔
      U none x ∨ U none z := by
    unfold B
    rw [arr,forest.tm.left,forest.tm.right]
    constructor
    · intro h
      apply Classical.byContradiction
      intro k
      exact h _ (here _) ((fitsTwo _ _ _).mpr
        ⟨(s x).mpr (fun a => k (.inl a)),(s z).mpr (fun a => k (.inr a))⟩)
    rintro h (_|j) _ b
    · rw [fitsTwo,s,s] at b
      exact False.elim (h.elim b.1 b.2)
    exact fun _ => trivial
  constructor
  · exact fun h => v.mp (h base (markedOK _) rfl)
  intro h X _ k
  change X = base at k
  exact k.symm ▸ v.mpr h

theorem forkRigid {x z} (a : rigid forest t x) (b : rigid forest t z) :
    rigid forest (F t) (fork x z) := by
  intro r
  unfold ChargedTests.test F fork need require arm omitArg use ask skip
  rw [ChargedTests.fixed _ _ _ _ _ (by rw [forest.ty.left];exact ExactResources.singleNe _)]
  have e := ChargedTests.weak (market (freeRates forest)) t 0
    (ChargedTests.priced (freeRates forest).term) (ExactResources.empty _ _)
  unfold rigid ChargedTests.test at a b
  simp only [ChargedTests.interp,forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,
    addSupply,oneSupply,zeroSupply,weightOne,FiniteSpecialisation.Relative.a]
  simp only [forest] at e a b
  simp only [front] at *
  simp only [e,a,b]
  simp [SwappedModels.add,ChargedTests.priced,freeRates]

theorem separateAt {e r} (a : Embeds 0 (F t) t e r) :
    ∃ z, rigid forest t z ∧ separates t z := by
  obtain ⟨f,_,v,h⟩ := every forest a
  let z := fun i => f (probe i)
  have d (i) : rigid forest t (z i) :=
    ChargedTests.forces a (v _) (ChargedTests.basic (guardedProbe _ i) a.1)
  have eq (p i) : test (mode p) t none (z i) ↔ unanimous p i :=
    (h _ _ _).symm.trans (sample p _ i)
  let q := fork (z 0) (z 1)
  have k (p) : test (mode p) t none (f q) ↔ unanimous p 0 ∨ unanimous p 1 :=
    (h _ _ _).symm.trans ((eitherArm _ _ _ _).trans (or_congr (eq p 0) (eq p 1)))
  refine ⟨f q,ChargedTests.forces a (v _) (forkRigid (d 0) (d 1)),?_,?_⟩
  · intro i l
    apply (k _).mpr
    have u : unanimous (fixed i false) i := fun _ r _ s =>
      (r.resolve_left (fun n => n rfl)).trans (s.resolve_left (fun n => n rfl)).symm
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact .inl u
    exact .inr u
  intro u
  have v (i) (j : unanimous both i) : False :=
    Bool.false_ne_true (j false trivial true trivial)
  exact ((k _).mp u).elim (v 0) (v 1)

theorem obstruct (s : stable t) (e r) : ¬ Embeds 0 (F (W t)) (W t) e r := by
  intro a
  obtain ⟨z,b,h,l⟩ := separateAt a
  obtain ⟨_,x,_,_,_,_,k,_⟩ := factor a b
  apply l
  apply (k _ (onMode _) _).mpr
  exact (fitsMembers _ _).mpr (fun y u => s y (fun i v =>
    (fitsMembers _ _).mp ((k _ (onMode _) _).mp (h i v)) _ u))

theorem independent (e r) : ¬ Embeds 0 (F (W Jty)) (W Jty) e r := obstruct stableJ e r

end F17.EmptyPath
