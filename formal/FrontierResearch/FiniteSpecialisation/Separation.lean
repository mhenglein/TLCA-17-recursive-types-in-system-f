import FrontierResearch.FiniteSpecialisation.Reader
import FrontierResearch.FiniteSelectors.Law

namespace F17.FiniteSpecialisation
open Diagonal ProperSubtree
theorem noRecursor (p : Bool) {c r input f}
    (hc : Has 0 [] c (.arr input (T p)))
    (hr : Has 0 [] r (Interaction.recursion (T p) f)) :
    ¬ Algebra.Law (T p) c r := by
  apply FiniteSelectors.noRule _ _ _ hc hr
  · cases p <;> simp [T,H,Q,R,a,bit,sel,Ty.liftAt,Ty.ok]
  · cases p <;> simp [T,H,Q,R,a,bit,sel,Ty.liftAt,check,safe,Instances.sign]
  · cases p <;> simp [T,H,Q,R,a,bit,sel,Ty.liftAt,covers,Ty.ok,FiniteSelectors.selectors]
    exact ⟨2,rfl⟩
end F17.FiniteSpecialisation
