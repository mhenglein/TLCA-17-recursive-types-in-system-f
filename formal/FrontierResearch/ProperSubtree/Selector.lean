import FrontierResearch.ProperSubtree.Interval

/-! The mixed proof for I uses closure under arbitrary unions.
Two projections prevent the same claim for the two-input selector. -/
namespace F17.ProperSubtree.Selector
open Pure.Model Diagonal
open Tags (initial bot ap absD eval constFin closedAbs cp)
open Tags.Boundary (finId)
open Square (joinD combine)

def K := Ty.all (.arr (.var 0) (.arr (.var 0) (.var 0)))
def left := absD (fun _ => absD (fun x => absD (fun _ => x)))
def right := absD (fun _ => absD (fun _ => absD (fun x => x)))
def options : Tags.Can := ⟨fun x => x = bot ∨ x = code I ∨ x = code vv,.inl rfl⟩

theorem cont : Tags.Fin (fun x => absD (fun _ => x)) :=
  fun x a => finId x (cod a)

theorem first (t) {x y} (p : Closed x) (q : Closed y) :
    ap (ap (ap left (code t)) x) y = x := by
  rw [left,eval (constFin _) (show Closed (code t) from cp _),eval cont p,eval (constFin _) q]

theorem second (t) {x y} (p : Closed x) (q : Closed y) :
    ap (ap (ap right (code t)) x) y = y := by
  rw [right,eval (constFin _) (show Closed (code t) from cp _),eval (constFin _) p,eval finId q]

theorem counterexample {W : Policy} (h : W vv options) :
    Closed left ∧ Closed right ∧ holds W K initial left ∧ holds W K initial right ∧
    ¬ holds W K initial (joinD left right) := by
  refine ⟨closedAbs (constFin _) (fun _ _ => closedAbs cont (fun _ p =>
    closedAbs (constFin _) (fun _ _ => p))),
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
    closedAbs finId (fun _ p => p))),?_,?_,?_⟩
  · intro t _ c _ x p v y q _
    rw [first t p q]
    exact v
  · intro t _ c _ x p _ y q v
    rw [second t p q]
    exact v
  intro m
  have x : Closed (code I) := cp _
  have y : Closed (code vv) := cp _
  have z : options.holds (ap (ap (ap (joinD left right) (code vv)) (code I)) (code vv)) :=
    m vv validVV options h _ x (show options.holds (code I) from .inr (.inl rfl))
      _ y (show options.holds (code vv) from .inr (.inr rfl))
  rw [combine,combine,combine,first vv x y,second vv x y] at z
  have a : joinD (code I) (code vv) (key I) := .inl .refl
  have b : joinD (code I) (code vv) (key vv) := .inr .refl
  rcases z with e|e|e
  · exact (show bot (key I) from e ▸ a)
  · rw [e,hit] at b; exact (by decide : I ≠ vv) b
  · rw [e,hit] at a; exact (by decide : vv ≠ I) a

theorem boundary {W : Policy} (h : W vv options) :
    ¬ Interval.stable (holds W K initial) := by
  obtain ⟨_,_,l,r,z⟩ := counterexample h
  intro m
  apply z
  apply m
  intro a v
  rcases v with b|b
  · exact ⟨_,l,fun _ j => .inl j,b⟩
  · exact ⟨_,r,fun _ j => .inr j,b⟩

end F17.ProperSubtree.Selector
