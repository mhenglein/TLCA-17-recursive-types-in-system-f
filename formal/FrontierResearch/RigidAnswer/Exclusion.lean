import FrontierResearch.RigidAnswer.Coverage

namespace F17.RigidAnswer
open Instances (sign)

/-- Every topmost universal (reached by traversing arrows only)
uses the answer at most at one sign. Its bound variables are unrestricted. -/
def separated : Ty → Prop
  | .var _ => True
  | .arr u v => separated u ∧ separated v
  | .all u => sign true 1 u ∨ sign false 1 u

theorem detachedAtRoot {t} (s : separated t) : detached 0 t := by
  induction t with
  | var => trivial
  | arr a b p q => exact ⟨p s.1,q s.2⟩
  | all b => exact .inl s

theorem mixed_required {k n e d} (a : Embeds k (body n) n e d) : ¬ separated n :=
  fun s => linked_required a (detachedAtRoot s)

end F17.RigidAnswer
