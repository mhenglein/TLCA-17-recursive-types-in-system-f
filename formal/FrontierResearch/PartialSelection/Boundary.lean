import FrontierResearch.PartialSelection.Pair

/-! At the base test neither offer is partial. Each extension breaks one of the two premises. -/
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

variable {m k : Nat}

theorem oldGate (A : Frame) (k : Nat) (a : k ≤ 1) :
    gate (step A) 0 (select A both) none (reject A.fresh k) := by
  unfold gate allT reject need require
  rw [forest.ty.left,forest.ty.right]
  rintro (_|⟨b,i⟩) e L X v f
  · have l := A.large
    rcases seen _ (A := A) (m := 0) v f with
      (⟨c,_⟩|⟨_,rfl|rfl⟩|⟨c,_⟩|⟨c,_⟩|⟨c,_⟩)|⟨c,_⟩
    · omega
    · exact (atRoot nilR).mpr (fun ⟨_,h⟩ => False.elim h)
    · exact (atRoot both).mpr (fun _ _ => trivial)
    · omega
    · omega
    · omega
    · simp [changeAt] at c
  unfold args
  rw [atOne]
  rintro (_|⟨c,j⟩) g _
  · cases g
  rw [atOne]
  rintro (_|⟨_,_⟩) h _
  · cases h
  trivial

theorem changed (A : Frame) (k : Nat) (a : k ≤ 1) :
    ¬gate (step A) (4+k) (select A both) none (reject A.fresh k) := by
  intro h
  have u : (step A).permits (4+k) none (label (A.fresh+k)) (select A chosen) :=
    (pattern A).supply k a
  have v := chooseAt (A := step A) (f := args (step A) (4+k) (select A both)) h u
  exact (atRoot chosen).mp v ⟨some true,by simp [chosen]⟩ none rfl

theorem oldLast (A : Frame) :
    last (step A) 0 (select A both) none (tailTest A.fresh) := by
  unfold last allT tailTest need require
  rw [forest.ty.left,forest.ty.right]
  rintro (_|⟨b,i⟩) e L X v f
  · obtain ⟨b,rfl⟩ := (pattern A).singleOnly (m := 0) v f
    rw [atOne]
    rintro (_|⟨_,_⟩) _ g
    · exact g
    trivial
  rw [atOne]
  rintro (_|⟨_,_⟩) g _
  · cases g
  trivial

theorem laterLast (A : Frame) (m) (b i) (Y : Tab A)
    (h : last (step A) m Y (some (b,i)) (tailTest A.fresh)) :
    Y (some (b,i)) y := by
  have u : (step A).permits m (some (b,i)) (label (A.fresh+2)) (constT _ True) :=
    ⟨fun _ _ _ _ a => a,A.later (A.extra _ _ (by omega) True) (A.first i)⟩
  have w := chooseAt (A := step A) (f := fun Z => arr (step A) Z Y) h u
  exact (atOne (A := step A) _ _ _ _ _).mp w _ ((step A).refl _) trivial

end F17.PartialSelection
