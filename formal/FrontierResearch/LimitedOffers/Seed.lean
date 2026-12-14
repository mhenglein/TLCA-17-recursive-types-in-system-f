import FrontierResearch.LimitedOffers.Single

/-! Every result path has one fully guarded token which is false at the root and true at all tips, for all three menus. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open ChoiceUnions (Assignment init marked atLeaves)
open ChargedTests (guarded)

theorem baseOnly {a X} (v : options a 0 X) : X = base := by
  rcases v with (⟨_,h⟩|⟨h,_⟩|⟨h,_⟩)|⟨_,h,_⟩
  · exact h
  all_goals omega

theorem offerBase (a) : options a 0 base := .inl (.inl ⟨rfl,rfl⟩)

noncomputable def seed : Ty → Node
  | .var _ => y
  | .arr _ t => omitArg (seed t)
  | .all t => need 0 (seed t)

theorem guardedSeed (t) : guarded forest t (seed t) := by
  induction t with
  | var _ => trivial
  | arr _ t _ h =>
    rw [seed,guarded,omitArg,skip,forest.tm.left,forest.tm.right]
    exact ⟨(fitsMembers _ _).mp (fitsEmpty _),h⟩
  | all _ h =>
    rw [seed,guarded,need,require,forest.ty.left,forest.ty.right]
    exact ⟨ExactResources.singleNe _,h⟩

theorem atSeed (a : Nat) (t k) (h : t.ok k) (σ : Assignment forest)
    (v : ∀ j, j < k → σ j = base) (w) :
    interp (menu a) t σ w (seed t) ↔ w ≠ none := by
  induction t generalizing k w σ with
  | var j =>
    rw [seed,interp,v j h]
    cases w
    · exact iff_of_false id (fun f => f rfl)
    exact iff_of_true (fun _ => trivial) (by simp)
  | arr _ t _ g =>
    simp only [seed,interp,omitArg,skip,TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right]
    refine ⟨fun e => (g _ h.2 _ v _).mp (e _ (here _) (fitsEmpty _)),?_⟩
    intro y j l _
    exact (g _ h.2 _ v _).mpr ((l.resolve_left y) ▸ y)
  | all _ g =>
    simp only [seed,interp,need,require,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right]
    have b : ∀ j, j < k+1 → front base σ j = base := by
      rintro (_|j) u
      · rfl
      exact v j (by omega)
    constructor
    · exact fun e => (g _ h _ b _).mp (e _ _ (chosen (offerBase a)) (atLabel _))
    intro e L X r f
    rw [baseOnly (atLabelOnly _ r f)]
    exact (g _ h _ b _).mpr e

theorem seedAt (a : Nat) (o : s.ok 0) (w) : test (menu a) s w (seed s) ↔ w ≠ none :=
  atSeed _ _ _ o (init forest) (by simp) _

end F17.LimitedOffers
