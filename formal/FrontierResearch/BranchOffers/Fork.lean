import FrontierResearch.BranchOffers.Arm

/-! With later tests included, the two requests detect the two independent menu changes. -/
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

open EarlierChoice (box)
open EmptyPath (fitsTwo)
variable {m i : Nat} {s : Ty} {z : Node}

noncomputable def fork (z : Node) :=
  need 7 (forest.tm.code (single (arm 4 z) + single (arm 5 z)) y)

theorem ensure (p : Pair) (V A : Mark) (i : Nat) (b : 4 ≤ i) (j : World) (z)
    (g : block p V A j (arm i z)) : A j y := by
  have k : (star p).permits (label i) (constant False) :=
    .inr ⟨i,b,rfl,False,rfl⟩
  have h := g _ _ k (by rw [arm,need,require,Slot.left];exact atLabel _)
  rw [arm,need,require,Slot.right,useAt] at h
  have u := h j (here _) (by rw [useAt];exact fun _ _ w => False.elim w)
  rw [useAt] at u
  exact u j (here _) (ChoiceUnions.layerLater (star p) _ (below j) _ (laterSpot p _))

theorem higher (m) (U : View) (p) (z) : (pack m U).high p none (fork z) := by
  intro L A _ _ j _ u
  rw [fork,need,require,Slot.right,Slot.left,fitsTwo] at u
  rw [fork,need,require,Slot.right,Slot.right]
  exact ensure p (U.high p) A 4 (by decide) j z u.1

theorem detects (m) (o : s.ok 0) (u : Signal s z) :
    sees m (box s) (fork z) ↔ m = 4 ∨ m = 5 := by
  change (value m (box s)).now _ ↔ _
  rw [atBox _ o]
  constructor
  · intro h
    have b := h.2 _ _ (allAt m) (by rw [fork,need,require,Slot.left];exact atLabel _)
    apply Classical.byContradiction
    intro n
    exact b.2 (by
      rw [fork,need,require,Slot.right,Slot.left,fitsTwo]
      exact ⟨(armAt m u (.inl rfl)).mpr (fun e => n (.inl e.symm)),
        (armAt m u (.inr rfl)).mpr (fun e => n (.inr e.symm))⟩)
  intro h
  refine ⟨fun p => higher m _ p z,?_⟩
  intro L Y v f
  rw [fork,need,require,Slot.left] at f
  rw [atSeven v f]
  refine ⟨fun _ _ _ _ => trivial,fun g => ?_⟩
  rw [fork,need,require,Slot.right,Slot.left,fitsTwo] at g
  exact False.elim (h.elim (fun e => (armAt m u (.inl rfl)).mp g.1 e.symm)
    (fun e => (armAt m u (.inr rfl)).mp g.2 e.symm))

theorem separateAt (o : s.ok 0) (u : Signal s z) : separates (box s) (fork z) :=
  ⟨(detects _ o u).mpr (.inl rfl),(detects _ o u).mpr (.inr rfl),
    fun h => by have := (detects _ o u).mp h;omega⟩

end F17.BranchOffers
