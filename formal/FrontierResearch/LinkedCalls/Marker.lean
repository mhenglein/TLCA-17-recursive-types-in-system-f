import FrontierResearch.BoundArguments.Together
import FrontierResearch.ArbitraryCarrier.Cut

/-! Introduce the test at the binder of the final variable. -/
namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (ap bot cb cp absD constFin extendAt initial tiny)
open Returning (endsAt)

def internal : Ty → Prop
  | .var _ => False
  | .arr _ b => internal b
  | .all b => endsAt 0 b ∨ internal b

theorem result {a k} (o : Ty.ok k a) :
    internal a ∨ ∃ j, j < k ∧ endsAt j a := by
  induction a generalizing k with
  | var j => exact .inr ⟨j,o,by simp [endsAt]⟩
  | arr a b _ h => exact h o.2
  | all b h =>
    rcases h o with s | ⟨_|j,d,e⟩
    · exact .inl (.inr s)
    · exact .inl (.inl e)
    · exact .inr ⟨j,Nat.lt_of_succ_lt_succ d,e⟩

theorem bound {a} (o : Ty.ok 0 a) : internal a :=
  (result o).resolve_right fun ⟨_,d,_⟩ => Nat.not_lt_zero _ d

theorem keep {τ} (o : legal τ) (a d) {j} (lt : j < d) :
    endsAt j (fill τ a d) ↔ endsAt j a := by
  refine ⟨filledEnd o _ _ lt,?_⟩
  clear o
  induction a generalizing d j with
  | var k =>
    intro e
    simp [endsAt] at e
    subst k
    simp [fill,lt,endsAt]
  | arr _ b _ p => exact p d lt
  | all b p => exact p (d+1) (Nat.succ_lt_succ lt)

def mark (i : Ty) : Ty → D
  | .var _ => bot
  | .arr _ b => absD (fun _ => mark i b)
  | .all b => if endsAt 0 b then spike i else absD (fun _ => mark i b)

theorem preserve {τ} (o : legal τ) (i a d) (v : internal a) :
    mark i (fill τ a d) = mark i a := by
  induction a generalizing d with
  | var => contradiction
  | arr _ b _ p => rw [fill,mark,mark,p d v]
  | all b p =>
    by_cases e : endsAt 0 b
    · rw [fill,mark,mark,if_pos e,if_pos ((keep o b _ (Nat.zero_lt_succ d)).mpr e)]
    rw [fill,mark,mark,if_neg e,if_neg (mt (keep o b _ (Nat.zero_lt_succ d)).mp e),
      p _ (Or.resolve_left v e)]

theorem closed (i a) : Closed (mark i a) := by
  induction a with
  | var => exact cb
  | arr _ _ _ h => exact Tags.closedAbs (constFin _) (fun _ _ => h)
  | all _ h =>
    rw [mark]
    split
    · exact cp _
    · exact Tags.closedAbs (constFin _) (fun _ _ => h)

theorem reject {W : Policy} {i} (o : Ty.ok 0 i) (u : W i tiny) {a} (v : internal a) :
    ¬ holds W a initial (mark i a) := by
  induction a with
  | var => contradiction
  | arr _ b _ p =>
    intro h
    have t := h bot cb (basic _ _ _)
    rw [mark,Tags.eval (constFin _) cb] at t
    exact p v t
  | all b p =>
    intro h
    have t := h i o _ u
    rw [mark,Tags.same] at t
    split at t
    · rw [onTag] at t
      exact rejects o u b t
    · rw [Tags.eval (constFin _) (show Closed (code i) from cp _)] at t
      exact p (Or.resolve_left v (by assumption)) t

end F17.LinkedCalls
