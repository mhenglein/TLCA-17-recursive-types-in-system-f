import FrontierResearch.EarlierChoice.Starter

/-! The second handler request forces the result on the star. Initially it has an impossible premise, leaving the first request to test the child. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open NestedChoices (F sample)
open ChoiceUnions (need use omitArg y useAt)

noncomputable def first (z) := omitArg (use z y)
noncomputable def stop := use (gate 2 y) (omitArg y)
noncomputable def take (z) :=
  need 1 (forest.tm.code (single (first z) + single stop) y)

theorem requests {A : Type} (P : Pred A) (x y) :
    fits P (single x + single y) ↔ P x ∧ P y := by
  change fits P (bag [x,y]) ↔ _
  simp [ExactResources.fitsAt]

theorem laterF (p U z) : (funV p U).thenAt none (take z) := by
  intro L X _ _
  change arr forest (arr forest (ChoiceUnions.layer (policy p) X)
    (arr forest U.thenAt X)) X none (forest.ty.result (take z))
  rw [take,need,require,Slot.right,arr,Slot.left,Slot.right]
  intro i h b
  rw [requests,stop,useAt] at b
  have m := ChoiceUnions.layerLater (policy p) X h _ (openLater keyTwo p (start X) y)
  have u := b.2 i (here _) m
  rw [arr,omitArg,skip,Slot.left,Slot.right] at u
  exact u _ (here _) (fitsEmpty _)

theorem earlyF (p U z) : (funV p U).now (take z) ↔ U.now z := by
  let G := implies (layer p laterOnly) (implies U laterOnly)
  have b : G.now stop := by
    refine ⟨fun _ _ _ _ _ _ => trivial,fun h => ?_⟩
    rw [stop,use,ask,Slot.left,fitsOne] at h
    exact False.elim (barred _ h)
  have g : G.now (first z) ↔ ¬U.now z := by
    constructor
    · intro h v
      have u := h.2 (by rw [first,omitArg,skip,Slot.left];exact fitsEmpty _)
      rw [first,omitArg,skip,Slot.right,use,ask] at u
      exact u.2 (by rw [Slot.left,fitsOne];exact v)
    intro e
    refine ⟨fun _ _ _ _ _ _ => trivial,fun _ => ⟨fun _ _ _ => trivial,?_⟩⟩
    rw [first,omitArg,skip,Slot.right,use,ask,Slot.left,fitsOne]
    exact fun h => False.elim (e h)
  constructor
  · intro v
    apply Classical.byContradiction
    intro e
    have h := v.2 _ _ keyOne.first (by rw [take,need,require,Slot.left];exact ChoiceUnions.atLabel 1)
    rw [take,need,require,Slot.right] at h
    exact h.2 (by rw [Slot.left,requests]; exact ⟨g.mpr e,b⟩)
  intro v
  refine ⟨laterF p U z,?_⟩
  intro L X a l
  rw [take,need,require,Slot.left] at l
  rw [atOne a l,take,need,require,Slot.right]
  refine ⟨fun _ _ _ => trivial,?_⟩
  rw [Slot.left,requests]
  exact fun h => False.elim (g.mp h.1 v)

theorem doubleF (s) : Hidden (F (F s)) (take sample) := by
  constructor
  · intro p
    rw [← isOld,expandF]
    exact laterF _ _ _
  intro p
  change (see p (F (F s)) emptyV).now _ ↔ _
  rw [expandF,earlyF]
  exact startNow _ _

end F17.EarlierChoice
