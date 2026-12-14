import FrontierResearch.PackageDepth.Pattern

/-! Ask whether at least one branch is selected. Away from the new root the empty choice suffices. -/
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
variable {A : Frame} {m k : Nat} {i j : A.W} {U X Y : V A} {L : Labels} {z : Node} {s : Ty}
open BranchOffers (first second ret)

noncomputable def pick (t) := need (t+2) (use (use d d) (omitArg (omitArg y)))
noncomputable def spot (t) := need (t+3) (use (pick t) y)
noncomputable def arm (t k z) := need (t+k) (use (use d z) (use (spot t) y))
noncomputable def fork (t z) := need (t+3)
  (forest.tm.code (single (arm t 0 z) + single (arm t 1 z)) y)

variable (P : Pattern A)
theorem fromChoice (C : P.I → Prop) (b) :
    arr A (P.region (fun c => c = b)) (P.region C) A.root (use d d) ↔ C b := by
  rw [atOne]
  constructor
  · exact fun g => (P.localAt _ _ _).mp (g _ (A.first _) ((P.localAt _ _ _).mpr rfl))
  intro h i _ a
  obtain ⟨_,rfl,k⟩ := P.higher a
  exact P.persists C k d ((P.localAt _ _ _).mpr h)

theorem askAt (m) (C : P.I → Prop) :
    handle A m (P.region C) (P.region (fun _ => True)) A.root (pick P.tag) ↔ ¬∃ b, C b := by
  rw [handleAt]
  have form (i X) : okHandle A m (P.region C) (P.region (fun _ => True)) X i (pick P.tag) ↔
      arr A X (P.region C) i (use d d) := by
    simp only [okHandle,first,second,third,ret,pick,need,use,omitArg,require,ask,skip,
      Slot.right,Slot.left,fitsOne,fitsEmpty,and_true]
  have eq : back (pick P.tag) = y := by
    simp only [back,ret,pick,need,use,omitArg,require,ask,skip,Slot.right]
  constructor
  · rintro h ⟨b,t⟩
    rw [eq] at h
    exact P.initial _ _ (h _ (A.refl _) _ _ (P.test m b)
      (by rw [pick,need,require,Slot.left];exact atLabel _) ((form _ _).mpr
        ((fromChoice P _ _).mpr t)))
  intro u j e L X v f w
  rw [eq]
  by_cases g : j = A.root
  · subst j
    rw [pick,need,require,Slot.left] at f
    obtain ⟨b,rfl⟩ := P.singleOnly v f
    exact False.elim (u ⟨b,(fromChoice P _ _).mp ((form _ _).mp w)⟩)
  exact P.allLater g y

theorem laterSpot (h : i ≠ A.root) (m U) : layer A m U i (spot P.tag) := by
  intro j e L Y v f
  rw [spot,need,require,Slot.right,atOne]
  intro w r g
  have n : w ≠ A.root := fun t => h (P.closed (by rw [← t]; exact A.trans e r))
  have b := chooseAt (f := fun X => arr A (arr A X U)
    (arr A (arr A X Y) (arr A (payload A m X) Y))) g (P.extra 2 (by decide) n)
  rw [atOne] at b
  have l := b _ (A.refl _) (by rw [atOne];exact fun _ _ a => False.elim a)
  rw [omitAt] at l
  have x := l _ (A.refl _)
  rw [omitAt] at x
  exact x _ (A.refl _)

theorem someAt (m) (C : P.I → Prop) :
    layer A m (P.region C) A.root (spot P.tag) ↔ ∃ b, C b := by
  constructor
  · intro h
    have k := chooseAt (f := fun Y => arr A (handle A m (P.region C) Y) Y) h (P.outer m)
    rw [atOne] at k
    exact Classical.byContradiction (fun u => P.initial _ _
      (k _ (A.refl _) ((askAt P m C).mpr u)))
  intro h j e L Y v f
  by_cases a : j = A.root
  · subst j
    rw [spot,need,require,Slot.left] at f
    rw [P.forced v f,spot,need,require,Slot.right,atOne]
    intro i _ g
    by_cases k : i = A.root
    · subst i
      exact False.elim ((askAt P m C).mp g h)
    exact P.allLater k _
  exact laterSpot P a m _ j (A.refl _) L Y v f

end F17.PackageDepth
