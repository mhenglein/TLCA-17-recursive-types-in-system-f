import FrontierResearch.LimitedOffers.Shape

/-! At a fixed tip the extra choice has a constant substitute. Induction gives equality even at arbitrary compound types. -/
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

open ChoiceUnions (Assignment)
variable {t : Tip}

theorem matchTip {L X} (g : (menu i).permits L X) (t) :
    ∃ Y, (menu 0).permits L Y ∧ X (some t) = Y (some t) := by
  rcases g with ⟨p,rfl|⟨j,rfl,h|⟨_,b,rfl⟩⟩⟩
  · exact ⟨_,(menu 0).all _ p,rfl⟩
  · exact ⟨_,chosen (.inl h),rfl⟩
  by_cases v : some t = some (0,false)
  · exact ⟨full,chosen (.inl (.inr (.inr ⟨b,.inr rfl⟩))),
      funext fun _ => propext (iff_of_true v trivial)⟩
  exact ⟨zero,chosen (.inl (.inr (.inr ⟨b,.inl rfl⟩))),
    funext fun _ => propext (iff_of_false v id)⟩

theorem tipSame (i t) (s : Ty) {σ τ : Assignment forest}
    (a : ∀ k, σ k (some t) = τ k (some t)) (z) :
    interp (menu i) s σ (some t) z ↔ interp (menu 0) s τ (some t) z := by
  induction s generalizing σ τ z with
  | var j => rw [interp,interp,a]
  | arr _ _ f g =>
    rw [interp,interp]
    constructor
    · intro h j r b
      rw [last r] at b ⊢
      exact (g a _).mp (h _ (here _) ((ChoiceUnions.fitsIff (f a) _).mpr b))
    intro h j r b
    rw [last r] at b ⊢
    exact (g a _).mpr (h _ (here _) ((ChoiceUnions.fitsIff (f a) _).mp b))
  | all _ f =>
    constructor
    · intro h L X u b
      have v : ∀ k, front X σ k (some t) = front X τ k (some t) := by
        rintro (_|j)
        · rfl
        exact a j
      exact (f v _).mp (h L X (overlap i _ _ u) b)
    intro h L X u b
    obtain ⟨Y,e,w⟩ := matchTip u t
    have v : ∀ k, front X σ k (some t) = front Y τ k (some t) := by
      rintro (_|j)
      · exact w
      exact a j
    exact (f v _).mpr (h L Y e b)

theorem sameAt (i s t z) : test (menu i) s (some t) z ↔ test (menu 0) s (some t) z :=
  tipSame i t s (fun _ => rfl) z

end F17.LimitedOffers
