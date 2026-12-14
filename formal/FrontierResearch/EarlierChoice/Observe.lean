import FrontierResearch.EarlierChoice.Small

/-! Reading an arbitrary star observation one stage early. The selected type can avoid the map argument on the star, but not at the predecessor. -/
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

open ChoiceUnions (y d need use omitArg choose atLabel useAt)
noncomputable def field (z : Node) := need 1 (use (use d z) (omitArg y))
noncomputable def item (z : Node) := need 1 (use (field z) y)
def boxV (p : Pair) (B : View) := allV p (fun Y => implies (blockV p B Y) Y)

def justY : Mark := fun _ z => z = y

theorem atOne {L X} (v : permit L X) (u : fits L (single 1)) : X = laterOnly := by
  rw [fitsOne] at u
  rcases v with ⟨rfl,_⟩|⟨_,rfl⟩|⟨rfl,_⟩
  · exact False.elim u
  · rfl
  cases u

theorem outside (p B z) : (boxV p B).thenAt none (item z) := by
  intro L Y v e
  change arr forest (blockV p B (start Y)).thenAt Y none (forest.ty.result (item z))
  rw [item,need,require,Slot.right,useAt]
  intro i h g
  have ok : (policy p).permits (label 1) justY :=
    choose (fun _ _ w => w) (.inl rfl)
  have a := g _ _ ok (by rw [field,need,require,Slot.left]; exact atLabel 1)
  change arr forest (arr forest justY B.thenAt)
    (arr forest (ChoiceUnions.layer (policy p) justY) Y) i (forest.ty.result (field z)) at a
  rw [field,need,require,Slot.right,useAt] at a
  have k := a i (here _) (by
    rw [useAt]
    intro j w t
    change d = y at t
    cases t)
  rw [omitArg,skip,arr,Slot.left,Slot.right] at k
  exact k i (here _) (fitsEmpty _)

theorem observe (p) {B : View} (w : Live B) (z) : (boxV p B).now (item z) ↔ B.thenAt none z := by
  have e := outside p B z
  have u : permit (label 1) laterOnly := .inr (.inl ⟨rfl,rfl⟩)
  have h : (blockV p B laterOnly).now (field z) ↔ ¬B.thenAt none z := by
    constructor
    · intro a b
      have f := a.2 _ _ u (by rw [field,need,require,Slot.left]; exact atLabel 1)
      rw [field,need,require,Slot.right,use,ask] at f
      have g := f.2 (by
        rw [Slot.left,fitsOne]
        constructor
        · rw [useAt]
          intro i hi _
          exact w.1 hi _ b
        rw [use,ask,Slot.left,fitsOne]
        exact fun q => False.elim q)
      rw [Slot.right,omitArg,skip] at g
      exact g.2 (by rw [Slot.left]; exact fitsEmpty _)
    intro n
    constructor
    · exact fun _ _ _ _ _ _ _ _ _ _ => trivial
    intro L X v l
    rw [field,need,require,Slot.left] at l
    rw [atOne v l,field,need,require,Slot.right,use,ask]
    refine ⟨fun _ _ _ _ _ _ => trivial,fun g => ?_⟩
    rw [Slot.left,fitsOne] at g
    have k := g.1
    rw [useAt] at k
    exact False.elim (n (k none (here _) trivial))
  constructor
  · intro v
    apply Classical.byContradiction
    intro n
    have k := v.2 _ _ u (by rw [item,need,require,Slot.left]; exact atLabel 1)
    rw [item,need,require,Slot.right,use,ask] at k
    exact k.2 (by rw [Slot.left,fitsOne];exact h.mpr n)
  intro b
  refine ⟨e,?_⟩
  intro L X v l
  rw [item,need,require,Slot.left] at l
  rw [atOne v l,item,need,require,Slot.right,use,ask]
  refine ⟨fun _ _ _ => trivial,fun g => ?_⟩
  rw [Slot.left,fitsOne] at g
  exact False.elim (h.mp g b)

end F17.EarlierChoice
