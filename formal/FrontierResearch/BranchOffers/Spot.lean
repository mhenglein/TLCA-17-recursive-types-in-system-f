import FrontierResearch.BranchOffers.Upper

/-! An H observation asking for a branch in the selected region. On each star, the constantly false hidden type makes the observation pass regardless of the region. -/
namespace F17.BranchOffers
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
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)
variable {p q : Pair} {R : Type} [Cost R]

variable {m i : Nat} {A X : View} {z : Node}

noncomputable def pick := need 6 (use (use d d) (omitArg (omitArg y)))
noncomputable def spot := need 7 (use pick y)

theorem atSeven {L} (v : permit m L A) (h : fits L (single 7)) : A = select allR := by
  rcases seen 7 v h with (⟨k,_⟩|⟨_,e⟩|⟨k,_⟩|⟨k,_⟩)|⟨_,k,_⟩
  · cases k
  · exact e
  all_goals omega

theorem atSix {L} (v : permit m L A) (h : fits L (single 6)) : ∃ p, A = select (one p) := by
  rcases seen 6 v h with (⟨k,_⟩|⟨k,_⟩|⟨_,e⟩|⟨k,_⟩)|⟨_,k,_⟩
  · cases k
  · cases k
  · exact e
  all_goals omega

theorem laterSpot (p : Pair) (U) : ChoiceUnions.layer (star p) U none spot := by
  intro L Y v h
  rw [spot,need,require,forest.ty.right,useAt]
  intro i r g
  have k : (star p).permits (label 6) (constant False) :=
    .inr ⟨6,by decide,rfl,False,rfl⟩
  have q := g _ _ k (by rw [pick,need,require,forest.ty.left];exact atLabel 6)
  rw [pick,need,require,forest.ty.right,useAt] at q
  have b := q i (here _) (by rw [useAt];exact fun _ _ u => False.elim u)
  simp only [omitArg,skip,arr,Slot.left,Slot.right] at b
  exact b i (here _) (fitsEmpty _) i (here _) (fitsEmpty _)

theorem get (C : Region) (p) :
    (implies (select (one p)) (select C)).now (use d d) ↔ C p := by
  constructor
  · intro h
    have b := h.1 p
    rw [useAt] at b
    exact b _ (here _) rfl
  intro h
  refine ⟨fun q => ?_,?_⟩
  · rw [useAt]
    rintro i _ (e : q = p)
    exact e.symm ▸ h
  rw [use,ask,Slot.left,fitsOne]
  exact fun w => False.elim w

theorem asked (m C) : (handle m (select C) (select allR)).now pick ↔ ¬∃ p, C p := by
  constructor
  · rintro h ⟨p,k⟩
    have b := h.2 _ _ (singleAt m p) (by rw [pick,need,require,Slot.left];exact atLabel 6)
    rw [pick,need,require,Slot.right,use,ask] at b
    have g := b.2 (by rw [Slot.left,fitsOne];exact (get _ _).mpr k)
    rw [Slot.right,omitArg,skip] at g
    have t := g.2 (by rw [Slot.left];exact fitsEmpty _)
    rw [Slot.right,omitArg,skip] at t
    exact t.2 (by rw [Slot.left];exact fitsEmpty _)
  intro h
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial,?_⟩
  intro L X v f
  rw [pick,need,require,Slot.left] at f
  obtain ⟨p,rfl⟩ := atSix v f
  rw [pick,need,require,Slot.right,use,ask]
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => trivial,fun g => ?_⟩
  rw [Slot.left,fitsOne] at g
  exact False.elim (h ⟨p,(get _ _).mp g⟩)

theorem someBranch (m C) : (layer m (select C)).now spot ↔ ∃ p, C p := by
  constructor
  · intro h
    have b := h.2 _ _ (allAt m) (by rw [spot,need,require,Slot.left];exact atLabel 7)
    rw [spot,need,require,Slot.right,use,ask] at b
    exact Classical.byContradiction fun n => b.2 (by
      rw [Slot.left,fitsOne];exact (asked _ _).mpr n)
  intro h
  refine ⟨fun p => laterSpot p _,?_⟩
  intro L Y v f
  rw [spot,need,require,Slot.left] at f
  rw [atSeven v f,spot,need,require,Slot.right,use,ask]
  refine ⟨fun _ _ _ _ => trivial,fun g => ?_⟩
  rw [Slot.left,fitsOne] at g
  exact False.elim ((asked _ _).mp g h)

end F17.BranchOffers
