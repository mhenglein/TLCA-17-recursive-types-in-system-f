import FrontierResearch.EmptyPath.Symmetry

/-! Two calls of the same label. Supply is unrestricted at
the tips, so each root test reads equality of two choices. -/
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


noncomputable def inner (i : Nat) := need (i+4) (use question y)
noncomputable def probe (i : Nat) := need (i+4) (use (use (inner i) (omitArg y)) y)

theorem perTip (p i b c k) :
    arr forest (arr forest (key k) (signal i b))
      (arr forest (arr forest (key k) (signal i c))
        (arr forest (payload (mode p) (key k)) (signal i c))) none maps ↔
    (k = (i,b) → k = (i,c) → False) := by
  unfold maps signal
  rw [rootAt _ _ _ _ (atTipOf _ _ (omittedAt _ _ (markedY _))),
    rootAt _ _ _ _ (omittedAt _ _ (markedY _)),skippedAt _ _ _ (markedOK _),
    access,access]
  rfl

theorem mismatch (p i b c) :
    handler (mode p) (signal i b) (signal i c) none question ↔ b ≠ c := by
  rw [handler,question,readAt]
  constructor
  · rintro h rfl
    exact (perTip p i b b (i,b)).mp (h _ (keyOK _) ⟨_,rfl⟩) rfl rfl
  rintro h X _ ⟨k,rfl⟩
  apply (perTip _ _ _ _ _).mpr
  rintro rfl e
  exact h (Prod.mk.inj e).2

theorem atInner (p i b) :
    layer (mode p) (signal i b) none (inner i) ↔ ∀ c, p i c → b = c := by
  rw [layer,inner,readAt]
  constructor
  · intro h c a
    have u := h (signal i c) (markedOK _) (.inr (.inr ⟨c,a,rfl⟩))
    unfold signal at u
    rw [rootFalse] at u
    exact Classical.byContradiction (fun d => u ((mismatch p i b c).mpr d))
  intro h X m v
  simp only [pick] at v
  rcases v with rfl|⟨c,rfl⟩|⟨c,a,rfl⟩
  · rw [useAt]; exact fun _ _ _ => trivial
  · rw [useAt]; exact fun _ e _ => m e _ rfl
  unfold signal
  rw [rootFalse]
  exact fun g => (mismatch p i b c).mp g (h c a)

def unanimous (p : Offer) (i) := ∀ b, p i b → ∀ c, p i c → b = c

theorem sample (p t i) : test (mode p) (F t) none (probe i) ↔ unanimous p i := by
  let U := test (mode p) t
  let B := fun A => arr forest (arr forest (layer (mode p) A) (arr forest U A)) A
  have e : test (mode p) (F t) = allT (mode p) B := by
    unfold test F B U
    simp only [interp,weak,unfoldT]
    rfl
  rw [e,probe,readAt]
  have v (b) : B (signal i b) none (use (use (inner i) (omitArg y)) y) ↔
      ∀ c, p i c → b = c := by
    unfold B signal
    rw [rootFalse,rootAt _ _ _ _ (omittedAt _ _ (markedY _)),skippedAt _ _ _ (markedOK _)]
    exact Classical.not_not.trans (atInner p i b)
  constructor
  · exact fun h b a => (v b).mp (h _ (markedOK _) (.inr (.inr ⟨b,a,rfl⟩)))
  intro h X m k
  simp only [pick] at k
  rcases k with rfl|⟨c,rfl⟩|⟨c,a,rfl⟩
  · unfold B; rw [useAt];exact fun _ _ _ => trivial
  · unfold B; rw [useAt];exact fun _ e _ => m e _ rfl
  exact (v c).mpr (h c a)

theorem guardedProbe (t i) : guarded forest (F t) (probe i) := by
  simp only [F,T,RAlg,a,probe,inner,question,maps,use,need,omitArg,guarded,require,ask,skip,
    forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,
    PairedTraces.atOne,BinderPrices.emptyArg,Ty.liftAt,forall_eq,forall_const,implies_true,true_and,
    and_true,false_implies]
  exact ⟨ExactResources.singleNe _,ExactResources.singleNe _,ExactResources.singleNe _⟩

end F17.EmptyPath
