import FrontierResearch.RigidAnswer.Bridge
import FrontierResearch.RigidAnswer.Least
import FrontierResearch.RigidAnswer.Specialize

/-! Criteria that hold at the ordinary Church carrier without supplying
the required open computation. -/
namespace F17.RigidAnswer
open Diagonal ProperSubtree

/-- At a closed instance with only the identity type as closed strict
subtrees, the existing two-polarity policy suffices. -/
theorem noIdentityInstance {n c r a f b} (o : Ty.ok 0 b) (on : Ty.ok 1 n)
    (g : check true (Ty.put 0 b n)) (u : ProperSubtree.covers (Exact.scope I) true (Ty.put 0 b n))
    (p : Has 1 [] c (.arr a n)) (v : Has 1 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r := by
  intro h
  exact Interval.noRule (closeType o on) g u (atHas o p) (atRec o v) (atLaw o on p v h)

namespace Church

theorem valid : C.ok 1 := by simp [C,input,Ty.ok]

theorem noRule {c r a f} (p : Has 1 [] c (.arr a C))
    (v : Has 1 [] r (Interaction.recursion C f)) : ¬ Algebra.Law C c r := by
  apply noIdentityInstance (b := I) (by simp [I,Ty.ok]) valid _ _ p v
  all_goals simp [C,input,Ty.put,I,Ty.liftAt,Ty.ok,check,safe,Instances.sign,ProperSubtree.covers,Exact.scope]

theorem boundary :
    (¬ Formula (fun a => test a C)) ∧
    (∀ c r, Has 1 [] c (.arr (body C) C) → Has 1 [] r (recTy C) → ¬ Algebra.Law C c r) :=
  ⟨obstruction,fun _ _ p v => noRule p v⟩

end Church
end F17.RigidAnswer
