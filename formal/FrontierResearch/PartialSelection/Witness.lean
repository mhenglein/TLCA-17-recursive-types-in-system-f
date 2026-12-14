import FrontierResearch.PartialSelection.Boundary

/-! One finite closed type has a rigid gap at every successor height. -/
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

theorem rejected (A : Frame) :
    ¬ sees (step A) 0 carrier (observe A.fresh) := by
  unfold sees
  rw [read]
  intro h
  have u := chooseAt (A := step A)
    (f := fun Y => arr (step A) (gate (step A) 0 Y) (arr (step A) (last (step A) 0 Y) Y))
    h ((pattern A).outer 0)
  have l := u none trivial (by
    rw [forest.tm.left,EmptyPath.fitsTwo]
    exact ⟨oldGate _ 0 (by decide),oldGate _ 1 (by decide)⟩)
  rw [forest.tm.right,atOne] at l
  exact l none trivial (oldLast _)

theorem passed (A : Frame) (k : Nat) (v : k ≤ 1) :
    sees (step A) (4+k) carrier (observe A.fresh) := by
  unfold sees
  rw [read]
  unfold allT observe need require
  rw [forest.ty.left,forest.ty.right]
  intro i _ L Y u f j e g
  rw [forest.tm.left,EmptyPath.fitsTwo] at g
  rw [forest.tm.right,atOne]
  rintro (_|⟨b,l⟩) h p
  · cases j with
    | some => cases h
    | none =>
      cases i with
      | some => cases e
      | none =>
        rw [(pattern A).forced (m := 4+k) u f] at g
        apply False.elim (changed A k v _)
        rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
        · exact g.1
        exact g.2
  exact laterLast A _ b l Y p

theorem gap (A : Frame) : Leap (step A) carrier (observe A.fresh) :=
  ⟨ChargedTests.basic (safe _) ok,passed A 0 (by decide),passed A 1 (by decide),rejected A⟩

theorem successor (n) : ∃ z, Leap (tower floor (n+1)) carrier z :=
  ⟨_,gap (tower floor n)⟩

end F17.PartialSelection
