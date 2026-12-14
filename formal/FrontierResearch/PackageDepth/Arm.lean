import FrontierResearch.PackageDepth.Spot

/-! In each request the map tests the old signal on all selected copies. An H input rules out an empty selection. -/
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

variable {P : Pattern A}

def Signal (P : Pattern A) (s : Ty) (z : Node) :=
  rigid forest s z ∧ ∀ m b, value A m s (P.atPoint b) z ↔ P.good b

theorem onMap (m) (C : P.I → Prop) (h : Signal P s z) :
    arr A (P.region C) (value A m s) A.root (use d z) ↔ ∀ b, C b → P.good b := by
  rw [atOne]
  constructor
  · exact fun g b w => (h.2 m b).mp (g _ (A.first _) ((P.localAt _ _ _).mpr w))
  intro g i _ v
  obtain ⟨b,w,r⟩ := P.higher v
  exact up A m s r z ((h.2 _ _).mpr (g b w))

theorem readyArm (m k) (C : P.I → Prop) (h : Signal P s z) :
    okField A m (value A m s) (P.region C) A.root (arm P.tag k z) ↔
    (∀ b, C b → P.good b) ∧ ∃ b, C b := by
  simp only [okField,first,second,arm,need,require,use,ask,Slot.right,Slot.left,fitsOne]
  exact and_congr (onMap _ _ h) (someAt P _ _)

theorem armAt (m) (a : k ≤ 1) (h : Signal P s z) :
    field A m (value A m s) (P.region (fun _ => True)) A.root (arm P.tag k z) ↔
      m ≠ 4+k := by
  rw [fieldAt]
  have eq : ret (arm P.tag k z) = y := by simp only [ret,arm,need,require,use,ask,Slot.right]
  rw [eq]
  constructor
  · rintro g rfl
    exact P.initial _ _ (g _ (A.refl _) _ _ (P.supply k a)
      (by rw [arm,need,require,Slot.left];exact atLabel _)
      ((readyArm _ k _ h).mpr ⟨fun _ => id,P.hit⟩))
  intro n j e L X v f g
  by_cases t : j = A.root
  · subst j
    rw [arm,need,require,Slot.left] at f
    obtain ⟨C,rfl,c⟩ := P.base k a v f
    have u := (readyArm m k C h).mp g
    exact False.elim (n (c u.1 u.2))
  exact P.allLater t _

theorem ensure (P : Pattern A) (m) (n : i ≠ A.root) (z)
    (g : field A m U Y i (arm P.tag 0 z)) : Y i y := by
  have w := chooseAt (f := fun X => arr A (arr A X U) (arr A (layer A m X) Y))
    g (P.extra 0 (by decide) n)
  rw [atOne] at w
  have a := w _ (A.refl _) (by rw [atOne];exact fun _ _ k => False.elim k)
  rw [atOne] at a
  exact a _ (A.refl _) (laterSpot P n m _)

theorem detects (m) (o : s.ok 0) (h : Signal P s z) :
    sees A m (box s) (fork P.tag z) ↔ m = 4 ∨ m = 5 := by
  rw [sees,atBox _ _ o,packAt]
  simp only [EmptyPath.requests,EmptyPath.lastNode,fork,need,require,Slot.left,Slot.right,
    EmptyPath.fitsTwo]
  constructor
  · intro g
    apply Classical.byContradiction
    intro n
    exact P.initial _ _ (g _ (A.refl _) _ _ (P.outer m) (atLabel _)
      ⟨(armAt m (k := 0) (by decide) h).mpr (by omega),
        (armAt m (k := 1) (by decide) h).mpr (by omega)⟩)
  intro g i e L Y v b r
  by_cases t : i = A.root
  · subst i
    rw [P.forced v b] at r
    have c := (armAt m (k := 0) (by decide) h).mp r.1
    have k := (armAt m (k := 1) (by decide) h).mp r.2
    omega
  exact ensure P m t z r.1

end F17.PackageDepth
