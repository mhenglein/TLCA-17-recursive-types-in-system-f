import FrontierResearch.PackageDepth.Forms

namespace F17.PackageDepth

open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)

variable {A : Frame} {m : Nat} {i j : A.W} {U B X Y : V A}

private theorem supportAt (A : Frame) (m) (X : V A) (i) :
    layer A m X i EmptyPath.support := by
  unfold layer allT EmptyPath.support
  simp only [TraceRelabeling.require]
  rw [TraceRelabeling.tySlot.left, TraceRelabeling.tySlot.right]
  intro j e L B p f
  change arr A (handle A m X B) B j (use EmptyPath.silent y)
  apply (atOne (A := A) (handle A m X B) B j EmptyPath.silent y).mpr
  intro k ek h
  obtain ⟨C, hc⟩ := A.common
  have hC : A.permits m k (label 3) C :=
    A.later (hc m) (A.first k)
  have hfit : fits (label 3) (forest.ty.arg (need 3
      (omitArg (omitArg (omitArg y))))) := by
    rw [need, TraceRelabeling.require, forest.ty.left]
    exact atLabel _
  have g := h k (A.refl _) _ _ hC hfit
  rw [EmptyPath.silent, need, TraceRelabeling.require, forest.ty.right] at g
  have g1 := (omitAt (A := A) (arr A C X)
    (arr A (arr A C B) (arr A (payload A m C) B)) k
    (omitArg (omitArg y))).mp g k (A.refl _)
  have g2 := (omitAt (A := A) (arr A C B)
    (arr A (payload A m C) B) k (omitArg y)).mp g1 k (A.refl _)
  have g3 := (omitAt (A := A) (payload A m C) B k y).mp g2 k (A.refl _)
  exact g3

theorem readH (A : Frame) (m t z) :
    sees A m (T t) (LimitedOffers.sourceH z) ↔ sees A m t z := by
  change interp A m (T t) (base A) A.root (LimitedOffers.sourceH z) ↔
    interp A m t (base A) A.root z
  rw [atH A m t (base A)]
  let U := value A m t
  change layer A m U A.root (LimitedOffers.sourceH z) ↔ U A.root z
  unfold layer allT LimitedOffers.sourceH TraceRelabeling.nextNode
  simp only [TraceRelabeling.require]
  rw [forest.ty.left, forest.ty.right]
  change (∀ j, A.le A.root j → ∀ L X, A.permits m j L X → fits L 0 →
    arr A (handle A m U X) X j
      (use (need 3 (use (omitArg z) (omitArg (omitArg y)))) y)) ↔ U A.root z
  let K : V A := fun i _ => U i z
  have Klive : live A.le K := by
    intro i j e x h
    exact (up A m t) e z h
  constructor
  · intro h
    have q := h A.root (A.refl _) _ _ (A.any Klive) (fitsEmpty _)
    have q' := (atOne (A := A) (handle A m U K) K A.root
      (need 3 (use (omitArg z) (omitArg (omitArg y)))) y).mp q
    have q'' := q' A.root (A.refl _) (by
      unfold handle allT
      rw [need,TraceRelabeling.require,forest.ty.left,forest.ty.right]
      intro k e L X p f
      apply (atOne (A := A) (arr A X U)
        (arr A (arr A X K) (arr A (payload A m X) K)) k
        (omitArg z) (omitArg (omitArg y))).mpr
      intro l el hxu
      apply (omitAt (A := A) (arr A X K) (arr A (payload A m X) K) l
        (omitArg y)).mpr
      intro n en
      apply (omitAt (A := A) (payload A m X) K n y).mpr
      intro o eo
      have hz := (omitAt (A := A) X U l z).mp hxu o
        (A.trans en eo)
      exact hz)
    simpa [K] using q''
  · intro h j e L X p f
    apply (atOne (A := A) (handle A m U X) X j
      (need 3 (use (omitArg z) (omitArg (omitArg y)))) y).mpr
    intro k ek hw
    have c : ∃ V, ∀ n, A.permits n A.root (label 3) V := A.common
    obtain ⟨C, hc⟩ := c
    have hC : A.permits m k (label 3) C :=
      A.later (hc m) (A.trans e ek)
    have hfit : fits (label 3) (forest.ty.arg (need 3
        (use (omitArg z) (omitArg (omitArg y))))) := by
      rw [need,TraceRelabeling.require,forest.ty.left]
      exact atLabel _
    have g := hw k (A.refl _) _ _ hC hfit
    rw [need,TraceRelabeling.require,forest.ty.right] at g
    change arr A (arr A C U) (arr A (arr A C X) (arr A (payload A m C) X)) k
      (use (omitArg z) (omitArg (omitArg y))) at g
    have a1 : arr A C U k (omitArg z) := by
      apply (omitAt (A := A) C U k z).mpr
      intro n en
      exact (up A m t) (A.first n) z h
    have g1 := (atOne (A := A) (arr A C U)
      (arr A (arr A C X) (arr A (payload A m C) X)) k
      (omitArg z) (omitArg (omitArg y))).mp g k (A.refl _) a1
    have g2 := (omitAt (A := A) (arr A C X) (arr A (payload A m C) X) k
      (omitArg y)).mp g1 k (A.refl _)
    have g3 := (omitAt (A := A) (payload A m C) X k y).mp g2 k (A.refl _)
    exact g3

theorem readF (A : Frame) (m t z) :
    sees A m (F t) (EmptyPath.N z) ↔ sees A m t z := by
  change interp A m (F t) (base A) A.root (EmptyPath.N z) ↔
    interp A m t (base A) A.root z
  rw [atF A m t (base A)]
  let U := value A m t
  change fBody A m U A.root (EmptyPath.N z) ↔ U A.root z
  unfold fBody allT EmptyPath.N
  simp only [TraceRelabeling.require]
  rw [forest.ty.left, forest.ty.right]
  change (∀ j, A.le A.root j → ∀ L X, A.permits m j L X → fits L 0 →
    arr A (arr A (layer A m X) (arr A U X)) X j
      (use (use EmptyPath.support (use z y)) y)) ↔ U A.root z
  constructor
  · intro h
    let K : V A := fun i _ => U i z
    have Klive : live A.le K := by
      intro i j e x h
      exact (up A m t) e z h
    have q := h A.root (A.refl _) _ _ (A.any Klive) (fitsEmpty _)
    have q1 := (atOne (A := A)
      (arr A (layer A m K) (arr A U K)) K A.root
      (use EmptyPath.support (use z y)) y).mp q A.root (A.refl _)
    have p1 : arr A (layer A m K) (arr A U K) A.root
        (use EmptyPath.support (use z y)) := by
      apply (atOne (A := A) (layer A m K) (arr A U K) A.root
        EmptyPath.support (use z y)).mpr
      intro k ek hs
      apply (atOne (A := A) U K k z y).mpr
      intro n en hu
      simpa [K] using hu
    have q2 := q1 p1
    simpa [K] using q2
  · intro h j e L X p f
    apply (atOne (A := A)
      (arr A (layer A m X) (arr A U X)) X j
      (use EmptyPath.support (use z y)) y).mpr
    intro k ek hp
    have hp' := (atOne (A := A) (layer A m X) (arr A U X) k
      EmptyPath.support (use z y)).mp hp k (A.refl _)
      (supportAt A m X k)
    have hu : U k z := (up A m t) (A.first k) z h
    exact (atOne (A := A) U X k z y).mp hp' k (A.refl _) hu

end F17.PackageDepth
