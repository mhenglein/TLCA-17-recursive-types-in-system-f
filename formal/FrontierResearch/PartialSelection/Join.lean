import FrontierResearch.PartialSelection.Cost

/-! At a Church sum, a single request on the chosen side reads exactly that side in every frame. -/
namespace F17.PartialSelection
open PackageDepth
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
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

def eitherT (s t : Ty) := Ty.all (.arr (.arr (s.liftAt 0) a) (.arr (.arr (t.liftAt 0) a) a))

noncomputable def left (z) := require forest 0 (use (use z y) (omitArg y))
noncomputable def right (z) := require forest 0 (omitArg (use (use z y) y))

def sumView (A : Frame) (m : Nat) (U B : V A) :=
  allT A m (fun Y => arr A (arr A U Y) (arr A (arr A B Y) Y))

theorem form (A m s t) : value A m (eitherT s t) =
    sumView A m (value A m s) (value A m t) := by
  unfold value eitherT sumView
  simp only [interp,weak]
  rfl

theorem well (o : s.ok 0) (p : t.ok 0) : (eitherT s t).ok 0 := by
  simp [eitherT,Ty.ok,Stream.liftClosed o,Stream.liftClosed p,Stream.larger o,Stream.larger p,a]

variable {m : Nat} {U B : V A}

theorem readLeft (w : live A.le U) :
    sumView A m U B A.root (left z) ↔ U A.root z := by
  unfold sumView allT left require
  rw [forest.ty.left,forest.ty.right]
  constructor
  · let Y : V A := fun i _ => U i z
    have u : live A.le Y := fun _ _ e _ h => w e z h
    intro h
    have c := h _ (A.refl _) _ _ (A.any u) (fitsEmpty _)
    dsimp only at c
    rw [atOne] at c
    have k := c _ (A.refl _) ((atOne _ _ _ _ _).mpr (fun _ _ r => r))
    exact (omitAt _ _ _ _).mp k _ (A.refl _)
  intro h j e L Y _ _
  rw [atOne]
  intro l p k
  rw [omitAt]
  intro i r
  exact (atOne _ _ _ _ _).mp k i r (w (A.first i) z h)

theorem readRight (w : live A.le B) :
    sumView A m U B A.root (right z) ↔ B A.root z := by
  unfold sumView allT right require
  rw [forest.ty.left,forest.ty.right]
  constructor
  · let Y : V A := fun i _ => B i z
    have u : live A.le Y := fun _ _ e _ h => w e z h
    intro h
    have c := h _ (A.refl _) _ _ (A.any u) (fitsEmpty _)
    dsimp only at c
    rw [omitAt] at c
    have k := c _ (A.refl _)
    rw [atOne] at k
    exact k _ (A.refl _) ((atOne _ _ _ _ _).mpr (fun _ _ r => r))
  intro h j e L Y _ _
  rw [omitAt]
  intro l p
  rw [atOne]
  intro i r k
  exact (atOne _ _ _ _ _).mp k i (A.refl _) (w (A.first i) z h)

end F17.PartialSelection
