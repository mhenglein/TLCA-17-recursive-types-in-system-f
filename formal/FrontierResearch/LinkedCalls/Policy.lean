import FrontierResearch.LinkedCalls.Marker

namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (ap bot cb cp initial tiny extendAt)
open Interaction (recursion)

def Fresh (n i : Ty) := Ty.ok 0 i ∧ rigid i ∧ i ≠ n

def main (n : Ty) (w : D) : Policy := fun j q =>
  j = n → q.holds w ∨ q.holds Fibre.hi ∨ ∃ i, Fresh n i ∧ q.holds (mark i n)

def privateAt (n : Ty) (w : D) (i : Ty) : Policy := fun j q =>
  main n w j q ∧ (j = i → q = top)

theorem markPass (n w i a σ) :
    side (main n w) (privateAt n w i) false a σ (mark i a) := by
  induction a generalizing σ with
  | var => exact empty _ _ _ _ _
  | arr _ _ _ h =>
    intro x c _
    rw [mark,Tags.eval (Tags.constFin _) c]
    exact h _
  | all b h =>
    intro j _ q u
    rw [mark]
    split
    next e =>
      by_cases v : j = i
      · exact every (σ := extendAt 0 q σ) e (u.2 v) _ _ _
      rw [offTag v]
      exact empty _ _ _ _ _
    next =>
      rw [Tags.eval (Tags.constFin _) (show Closed (code j) from cp _)]
      exact h _

theorem permit {n w} (o : Ty.ok 0 n) (e : w ≠ Fibre.hi)
    {later} (ok : later = true → holds (main n w) n initial w) :
    permits (main n w) (critical n later) := by
  intro a b τ σ f l h miss p
  by_cases t : safe 0 b
  · exact meet e t (p _ (filledClosed l _ _) _ (fun _ => .inl (.inr rfl)))
      (p _ (filledClosed l _ _) _ (fun _ => .inr (.inl (.inr rfl))))
  apply p _ (filledClosed l _ _)
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [interp,fill,holds] using h i
  intro g
  by_cases q : later = true ∧ a = n
  · obtain ⟨y,rfl⟩ := q
    left
    change holds _ _ σ w
    rw [fixed o _ σ initial]
    exact ok y
  exact False.elim (miss ⟨⟨v,τ,l,g⟩,fun z eq => q ⟨z,eq⟩,t⟩)

theorem failure {n a c r f} (o : Ty.ok 0 n) (p : Has 0 [] c (.arr a n))
    (z : Has 0 [] r (recursion n f)) (law : Algebra.Law n c r) (no : ¬ atSite n true r) :
    ¬ holds (main n (start n c)) n initial (start n c) := by
  intro h
  let W := main n (start n c)
  have hr : holds W (recursion n f) initial (raw n r) :=
    typing (permit o (Diagonal.distinct p) (fun _ => h)) z no (legalBase _)
      (fun _ e => False.elim ((differs _).2 e)) Stream.Raw.valid (by intro j t k; simp at k)
  obtain ⟨q,cut,sub⟩ := ArbitraryCarrier.recCut o law hr
    (fun e => False.elim ((differs _).2 e)) cb ⟨Tags.closedAp (closedRaw _ _) _,h⟩
  rcases cut.allowed rfl with g|g|⟨i,d,g⟩
  · exact cut.omits g
  · exact rejects (W := W) (differs n).1 (fun e => False.elim ((differs _).2 e)) n
      (sub _ ⟨cp _,g⟩).2
  · exact reject (W := W) d.1 (fun e => False.elim (d.2.2 e)) (bound o)
      (sub _ ⟨closed _ _,g⟩).2

end F17.LinkedCalls
