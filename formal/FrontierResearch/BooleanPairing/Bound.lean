import FrontierResearch.BooleanPairing.Natural
import FrontierResearch.BooleanPairing.Sites

namespace F17.BooleanPairing
open Rectangles

/-- Independent restrictions on the type and the actual program syntax.
No inhabitant or map to the empty type is required. -/
theorem necessary {t p l r} (h : Pair 0 t p l r) :
    (∀ m, ¬ stable m t) ∧ t ≠ Signal.T ∧
    (bad 0 0 [t,t] p ∨ bad 0 0 [] l ∨ bad 0 0 [] r) := by
  refine ⟨fun _ s => Sites.noStable s h,?_,Sites.site h⟩
  rintro rfl
  exact Signal.noNatural h

theorem fromRecursor {t c r} (v : Ty.ok 0 t) (hc : Has 0 [] c (.arr (F t) t))
    (hr : Has 0 [] r (.all (body t))) (e : law t c r) :
    (∃ d, Has 0 [] d (.arr t zero)) ∧ (∀ m, ¬ stable m t) ∧ t ≠ Signal.T := by
  have q := necessary (toPair (fromOpen v hc hr e))
  exact ⟨⟨_,toEmpty v hr⟩,q.1,q.2.1⟩

end F17.BooleanPairing
