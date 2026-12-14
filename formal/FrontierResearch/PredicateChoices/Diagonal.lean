import FrontierResearch.PredicateChoices.Program

namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (ap initial closedAp)
open Tags.Boundary (finId)
open MenuDiagonal (J)

variable {m d : Nat} {n : Ty} {c r : Tm}
  (o : n.ok 0) (hc : Has 0 [] c (.arr (F m n) n)) (t : solves m n c r)
  (l : Probes.limit c ≤ d) (v : Probes.limit r ≤ d)
include o hc t l v

theorem recognize (K z) :
    J (policy d K) n (encoded n c d m (z : Value).1) ↔ demand K m z :=
  transfer o hc t (menu d K l v) (openAt _ _ _) (prepared _ _) _

/-- Specializing the prompt constructor to a putative
definition of the complement leads to a mismatch. -/
theorem disagree (K) {f : D} (h : Closed f) :
    ∃ x : Value, J (policy d K) n x.1 ↔ demand K m ⟨ap f x.1,closedAp h _⟩ := by
  obtain ⟨g,w⟩ := MenuDiagonal.raw (F := fun x => encoded n c d m (ap f x))
    (encodedFin n c d m (Tags.finAp (Tags.constFin f) (Tags.finAp finId finId)))
    (fun _ => encodedGood _ _ _ _ _)
  exact ⟨⟨_,g⟩,(iff_of_eq (congrArg (J (policy d K) n) w)).trans
    (recognize o hc t l v K ⟨_,closedAp h _⟩)⟩

theorem obstruction (K) {f : D} (h : Closed f) :
    ¬ (∀ x : Value, ¬ J (policy d K) n x.1 ↔ demand K m ⟨ap f x.1,closedAp h _⟩) := by
  intro bad
  obtain ⟨x,y⟩ := disagree o hc t l v K h
  have k := y.trans (bad x).symm
  exact (fun p => k.mp p p) (k.mpr (fun p => k.mp p p))

end F17.PredicateChoices
