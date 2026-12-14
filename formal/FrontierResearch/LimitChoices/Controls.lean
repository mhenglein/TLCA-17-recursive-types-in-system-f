import FrontierResearch.LimitChoices.Copies
import FrontierResearch.ArbitraryCarrier.Controls

namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can ap)
open PredicateChoices (F subset Matrix demand)
open FiniteSpecialisation.Relative (a)
open ArbitraryCarrier (label iterLaw iterator)

def low (M : Matrix) (m : Nat) (K : D → Prop) :=
  reduces (fun x => ¬ K x) (fun z => ∃ h, demand M m ⟨z,h⟩)

def missesCopy (d : Nat) (S : Ty → Prop) :=
  ∃ j, ∀ t : Ty, t.ok 0 → ¬ S (copy d j t)

theorem bound {m d} {n : Ty} {c r} {M : Matrix}
    (s : Setting (menu d M) n (label (d+1)) c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (S : Nat → Ty → Prop) (miss : ∀ i, missesCopy d (S i))
    (K : Nat → Can) (u : ∀ i, subset (J (menu d M) n) (K i))
    (test : Nat → D → Prop) (extra : D → Prop)
    (localize : ∀ i p, Closed p → input (menu d M) m (relax (menu d M) n (S i) (K i)) p →
      test i (ap (raw n c) p))
    (detect : ∀ x, Closed x → approximable (menu d M) n x → (∀ i, test i x) →
      ((J (menu d M) n).holds x ↔ extra x)) :
    (∃ i, ¬ low M m (K i).holds) ∨ ¬ low M m extra := by
  have h (i) : ∃ f, Moves (menu d M) (S i) f := by
    obtain ⟨j,y⟩ := miss i
    exact ⟨_,avoid M y⟩
  rcases cost s t law S h K u test extra localize detect with ⟨i,v⟩|v
  · exact .inl ⟨i,impossible s t law (exact d M) v⟩
  exact .inr (impossible s t law (exact d M) v)

open Iteration in
theorem comparison :
    Has 0 [] wrap (.arr (F 0 M) M) ∧ Has 0 [] iter (iterator M (F 0 a)) ∧
    iterLaw M wrap iter ∧
    ∀ r, Has 0 [] r (Interaction.recursion M (F 0 a)) → ¬ Algebra.Law M wrap r := by
  refine ⟨typed,typedIter,law,?_⟩
  intro r t
  let d := max (Probes.limit wrap) (max (Probes.limit r) (max 1 (Probes.width M)))
  let K : Matrix := fun _ _ => True
  have h := setup ok typed d K (Nat.le_max_left _ _) (r := r)
    (by unfold d; omega) (by unfold d; omega)
  apply noFull h _ _ t
  · exact unrestricted _ _ _ (by unfold d; omega)
  exact unrestricted d K I (by simp only [I,Probes.width]; unfold d; omega) _

open FiniteSpecialisation in
theorem packages (d) (M : Matrix) :
    ∃ f g, Closed f ∧ Closed g ∧ ∀ z : PredicateChoices.Value,
      ((J (menu d M) Joint.N).holds (ap f z.1) ↔ demand M 0 z) ∧
      ((J (menu d M) Binary.N).holds (ap g z.1) ↔ demand M 0 z) := by
  obtain ⟨f,g,h,k,a⟩ := PredicateChoices.Field.reductions d
  exact ⟨_,_,h,k,a _ _ (exact d M) (unrestricted _ _ _ (Nat.zero_le _))⟩

end F17.LimitChoices
