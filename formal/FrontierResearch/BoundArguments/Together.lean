import FrontierResearch.BoundArguments.TwoMaps

/-! Combine C031 with the new variable condition. The two witnesses
cannot be the same occurrence. Allow replacement by any typed,
convertible choice of both programs. -/
namespace F17.BoundArguments
open Diagonal
open Returning (endsAt)
open Interaction (recursion)

theorem closedUnder {m a} (h : Has 0 [] m a) : Algebra.under m = m := by
  rw [Algebra.under,(Stream.typeFree h).1,Stream.still h,Stream.still h]

theorem change {c r c' r' n a f} (hc : Has 0 [] c (.arr a n))
    (hr : Has 0 [] r (recursion n f)) (hc' : Has 0 [] c' (.arr a n))
    (hr' : Has 0 [] r' (recursion n f)) (law : Algebra.Law n c r)
    (ec : Conv c c') (er : Conv r r') : Algebra.Law n c' r' := by
  have fold : Conv (Algebra.foldAt r) (Algebra.foldAt r') := by
    rw [Algebra.foldAt,Algebra.foldAt,closedUnder hr,closedUnder hr']
    exact .app (.inst _ er) .refl
  have cons : Conv (Algebra.under c) (Algebra.under c') := by
    rw [closedUnder hc,closedUnder hc']; exact ec
  exact .trans (.app fold.symm (.app cons.symm .refl))
    (.trans law (.app (.app .refl fold) .refl))

theorem together {b c r c' r' a f}
    (o : Ty.ok 0 (.all b)) (e : endsAt 0 b)
    (hc : Has 0 [] c (.arr a (.all b))) (hr : Has 0 [] r (recursion (.all b) f))
    (law : Algebra.Law (.all b) c r)
    (p : Form true 0 [] c' (.arr a (.all b))) (z : Has 0 [] r' (recursion (.all b) f))
    (ec : Conv c c') (er : Conv r r') :
    (atSite (.all b) false c' ∧ exposed (.all b) 0 [] c') ∨ atSite (.all b) true r' := by
  have h := change hc hr p.typed z law ec er
  by_cases g : atSite (.all b) true r'
  · exact .inr g
  exact .inl ⟨(Diagonal.necessary o p.typed z h).resolve_right g,
    (necessary o e p z h).resolve_right g⟩

theorem both {b c r c' a f}
    (o : Ty.ok 0 (.all b)) (e : endsAt 0 b) (u : bare (.all b))
    (hc : Has 0 [] c (.arr a (.all b))) (hr : Has 0 [] r (recursion (.all b) f))
    (law : Algebra.Law (.all b) c r)
    (p : Form true 0 [] c' (.arr a (.all b))) (ec : Conv c c') :
    atSite (.all b) false c' ∧ exposed (.all b) 0 [] c' :=
  (together o e hc hr law p hr ec .refl).resolve_right (impossible (Diagonal.unique u) r 0 [])

end F17.BoundArguments
