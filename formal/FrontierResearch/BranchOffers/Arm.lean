import FrontierResearch.BranchOffers.Spot

/-! The map requires every selected branch to be disjoint. The H input requires at least one selected branch. Only the added choice meets both conditions. -/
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

variable {m i : Nat} {s : Ty} {z : Node}

noncomputable def arm (i : Nat) (z) := need i (use (use d z) (use spot y))

theorem onMap (m C) (u : Signal s z) :
    (implies (select C) (value m s)).now (use d z) ↔ ∀ p, C p → separate p := by
  constructor
  · intro h p k
    have v := h.1 p
    rw [useAt] at v
    exact (u.2 p).mp (v _ (here _) k)
  intro h
  refine ⟨fun p => ?_,?_⟩
  · rw [useAt]
    intro j e a
    exact later (star p) s (ChoiceUnions.initOK forest) e _ ((u.2 p).mpr (h p a))
  rw [use,ask,Slot.left,fitsOne]
  exact fun w => False.elim w

theorem readyArm (m i C) (u : Signal s z) :
    readyAt m (value m s) (select C) (arm i z) ↔
    (∀ p, C p → separate p) ∧ ∃ p, C p := by
  simp only [readyAt,first,second,arm,use,need,ask,require,forest,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,fitsOne]
  exact and_congr (onMap _ _ u) (someBranch _ _)

theorem armAt (m) (u : Signal s z) (b : i = 4 ∨ i = 5) :
    (field m (value m s) (select allR)).now (arm i z) ↔ i ≠ m := by
  constructor
  · intro h e
    have v : options m i (select separate) := .inr ⟨e,b,rfl⟩
    exact fire h (chosen v) (by rw [arm,need,require,Slot.left];exact atLabel _)
      ((readyArm _ _ _ u).mpr ⟨fun _ => id,cleanPair,misses⟩)
  intro n
  apply check
  · exact fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  intro L X v f t
  rw [arm,need,require,Slot.left] at f
  rcases seen i v f with (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,rfl|⟨p,k,rfl⟩⟩)|⟨h,_⟩
  · omega
  · omega
  · omega
  · obtain ⟨_,_,d⟩ := (readyArm _ _ _ u).mp t
    exact False.elim d
  · exact False.elim (k (((readyArm _ _ _ u).mp t).1 p (.inr rfl)))
  exact False.elim (n h)

end F17.BranchOffers
