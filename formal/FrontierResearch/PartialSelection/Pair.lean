import FrontierResearch.PartialSelection.Gate

/-! With the selected answer the root can negate any arrow premise, while every later conclusion holds. -/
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

variable {m : Nat}

theorem negate (U : Tab A) (q) :
    arr (step A) U (select A both) none (use q y) ↔ ¬U none q := by
  rw [atOne]
  constructor
  · exact fun h => h none trivial
  rintro h (_|⟨_,_⟩) _ t
  · exact h t
  trivial

theorem pair (U V : Tab A) (q r) :
    arr (step A) U (arr (step A) V (select A both)) none (use q (use r y)) ↔
      (U none q → V none r → False) := by
  rw [atOne]
  constructor
  · exact fun h u => (negate V r).mp (h none trivial u)
  rintro h (_|⟨b,i⟩) _ t
  · exact (negate V r).mpr (h t)
  rw [atOne]
  rintro (_|⟨_,_⟩) e _
  · cases e
  trivial

theorem failsZero (A : Frame) (m i) :
    ¬zero (step A) m i (need (A.fresh+4) y) := by
  intro h
  have v := (step A).extra m (A.fresh+4) (Nat.le_refl _) False
  exact chooseAt (A := step A) (f := id) h ((step A).later v ((step A).first i))

theorem empty (C : Side → Prop) :
    arr (step A) (select A C) (zero (step A) m) none (use y (need (A.fresh+4) y)) ↔
      ¬ ∃ b, C b := by
  rw [atOne]
  constructor
  · exact fun h ⟨b,v⟩ => failsZero _ _ _ (h (some (b,A.root)) trivial v)
  rintro h (_|⟨b,i⟩) _ u
  · exact False.elim u
  exact False.elim (h ⟨b,u⟩)

theorem total (C : Side → Prop) :
    arr (step A) (select A both) (select A C) none (use y y) ↔ ∀ b, C b := by
  rw [atOne]
  constructor
  · exact fun h b => h (some (b,A.root)) trivial trivial
  rintro h (_|⟨b,i⟩) _ u
  · exact False.elim u
  exact h b

theorem atRoot (C : Side → Prop) :
    args (step A) m (select A both) (select A C) none
      (use (use (use y (need (A.fresh+4) y)) y) (use (use (use y y) y) y)) ↔
      ((∃ b, C b) → (∀ b, C b)) := by
  rw [args,pair,negate,negate,empty,total,Classical.not_not]
  exact ⟨fun h b => Classical.byContradiction (h b),fun h b c => c (h b)⟩

end F17.PartialSelection
