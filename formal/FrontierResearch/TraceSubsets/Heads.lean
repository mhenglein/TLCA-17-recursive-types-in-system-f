import FrontierResearch.TraceSubsets.Locate

/-! The returning heads are fixed too. In particular the
selected sequence contains one token of each head, and their
entire result paths have empty type slots. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}
open PairedTraces (Rel view cross compare onSingles nilLeft leafLeft labels)
open TraceRelabeling (tm ty)
open EmptyPath (never absent emptyPath down emptySlot)

theorem rootAnswers {R : Rel Nat Nat} {p z : Node} (a : R p.1 z.1) :
    (view (fun _ _ => False) R).term p z := by
  let L : Rel Nat Nat := fun _ _ => False
  have o (i j) (b : Prop) (h : b) : labels L b i j := by
    induction i using Nat.strongRecOn generalizing j with
    | ind i ih =>
      rw [labels];split
      · rename_i c;exact fun _ => ih _ c _
      exact h
  have r (i n v w) (b : R n w.1) : PairedTraces.read L R i n v w := by
    induction i using Nat.strongRecOn generalizing w with
    | ind i ih =>
      rw [PairedTraces.read];split
      · rename_i c;exact fun _ => ih _ c _ b
      exact o _ _ _ b
  exact r _ _ _ _ a

theorem leftSeen {x} (a : member x (first q n)) : ∃ i, i < n ∧ x = q i :=
  (fitsMembers (fun x => ∃ i, i < n ∧ x = q i) _).mp (sees.mpr (fun j h => ⟨j,h,rfl⟩)) _ a

theorem coded (f q i) (R : Rel Nat Nat) :
    (view (fun _ _ => False) R).term (source f q i) (source f q i) ↔ R i i := by
  let r := view (fun _ _ => False) R
  have u : cross r.term (first (gate f q) (i+1)) (first (gate f q) (i+1)) := by
    intro x h y k
    obtain ⟨a,_,rfl⟩ := leftSeen h
    obtain ⟨b,_,rfl⟩ := leftSeen k
    rw [gate,gate,r.poly,onSingles]
    intro v;exact False.elim v
  constructor
  · intro h
    unfold source at h
    rw [r.poly,r.arrow] at h
    exact (leafLeft _ _ _ _).mp (h (nilLeft _ _) u)
  exact fun h => rootAnswers h

theorem headAt (g : Select e d f) (i) : (chosen f i).1 = i := by
  let R : Rel Nat Nat := fun a _ => a ≠ i
  apply Classical.byContradiction
  intro h
  have u := (compare (view (fun _ _ => False) R) (direct g i) (direct g i)).mpr
    (rootAnswers (R:=R) h)
  exact (coded _ _ _ R).mp u rfl

theorem spine (g : Select e d f) (i) : emptyPath (chosen f i) := by
  have a : absent (chosen f i) := fun h =>
    (coded _ _ _ (fun _ _ => False)).mp ((compare never (direct g i) (direct g i)).mpr h)
  exact fun _ u => (emptySlot (down a u)).1

end F17.TraceSubsets
