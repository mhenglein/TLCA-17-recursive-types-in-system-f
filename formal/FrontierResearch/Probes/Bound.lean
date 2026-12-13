import FrontierResearch.Probes.Call

namespace F17.Probes
open Diagonal
open Interaction (recursion)
open Returning (endsAt)

/-- No restriction at all on the type applications of the constructor.
A proper match in the recursor is now necessary. -/
theorem necessary {b c r a f} (o : Ty.ok 0 (.all b)) (e : endsAt 0 b)
    (g : allowed (.all b)) (p : Has 0 [] c (.arr a (.all b)))
    (z : Has 0 [] r (recursion (.all b) f))
    (h : Algebra.Law (.all b) c r) : atSite (.all b) true r := by
  apply Classical.byContradiction
  intro m
  have k := constructorPasses (w := start (.all b) c) e g p
  exact noFix (accessible k (recursorPasses o k z m)) (self o h)

theorem noRule {b c r a f} (o : Ty.ok 0 (.all b)) (e : endsAt 0 b)
    (g : allowed (.all b)) (u : bare (.all b)) (p : Has 0 [] c (.arr a (.all b)))
    (z : Has 0 [] r (recursion (.all b) f)) : ¬ Algebra.Law (.all b) c r :=
  fun h => impossible (Diagonal.unique u) r 0 [] (Probes.necessary o e g p z h)

/-- M = ∀D.(∀X.(X→D)→X→D)→D. Even changing both programs cannot help. -/
theorem iterator {a f c r} (p : Has 0 [] c (.arr a Iter.M))
    (z : Has 0 [] r (recursion Iter.M f)) : ¬ Algebra.Law Iter.M c r := by
  apply Probes.noRule Iter.ok _ _ Iter.control.2.2.2.1 p z
  · rfl
  · simp [MIterator.body,MIterator.step,MIterator.stepBody,
      Ty.liftAt,allowed,check]

/-- The same reasoning applies to the iterator with body P. -/
theorem word {a f c r} (p : Has 0 [] c (.arr a (Hidden.M Hidden.word)))
    (z : Has 0 [] r (recursion (Hidden.M Hidden.word) f)) :
    ¬ Algebra.Law (Hidden.M Hidden.word) c r := by
  apply Probes.noRule (Hidden.good (f := Hidden.word) (Pok (Nat.zero_lt_succ _))) _ _ _ p z
  · rfl
  · simp [Hidden.word,P,MIterator.body,MIterator.step,MIterator.stepBody,Ty.liftAt,
      allowed,check,Instances.sign]
  · simp [Hidden.word,P,MIterator.body,MIterator.step,MIterator.stepBody,Ty.liftAt,bare,Ty.ok]

end F17.Probes
