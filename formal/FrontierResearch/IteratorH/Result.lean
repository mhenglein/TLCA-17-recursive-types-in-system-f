import FrontierResearch.IteratorH.Admission
import FrontierResearch.IteratorH.Open
import FrontierResearch.IteratorH.Consequences

namespace F17.Layered.IteratorH
open FiniteSpecialisation.Relative (T)
open LimitChoices.Iteration (wrap iter)
open ArbitraryCarrier (iterator iterLaw)

/-- The result allows an arbitrary constructor argument type and
arbitrary payload under the two binders of the step. -/
theorem exclusion : Exclusion := by
  intro c r f t hc hr
  exact criterion Open.closed Open.ordinary hc hr (member Open.fails hc)

theorem noRule {c r f t} (hc : Has 0 [] c (.arr t M))
    (hr : Has 0 [] r (Interaction.recursion M f)) : ¬ Algebra.Law M c r :=
  exclusion hc hr

theorem noSplit {e d} : ¬ Embeds 0 (T M) M e d := exclusion.noSplit

theorem mutualNoRule {n e d f g c r}
    (u : Embeds 0 M n e d) (v : Embeds 0 n M f g)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n H)) :
    ¬ Algebra.Law n c r := exclusion.mutualRule u v hc hr

theorem mutualNoSplit {n e d f g i l}
    (u : Embeds 0 M n e d) (v : Embeds 0 n M f g) :
    ¬ Embeds 0 (T n) n i l := exclusion.mutualSplit u v

/-- At H, iteration computes, each full type has an inhabitant and
neither the open full law nor an open split can be obtained. -/
theorem separation :
    M.ok 0 ∧ Has 0 [] wrap (.arr (T M) M) ∧ Has 0 [] iter (iterator M H) ∧
    iterLaw M wrap iter ∧ Has 0 [] toBody (.arr M (T M)) ∧
    Has 0 [] inhabit (Interaction.recursion M H) ∧
    (∀ e d, ¬ Embeds 0 (T M) M e d) ∧
    ∀ c r, Has 0 [] c (.arr (T M) M) → Has 0 [] r (Interaction.recursion M H) →
      ¬ Algebra.Law M c r := by
  obtain ⟨o,t,b,l,_,d,h⟩ := controls
  exact ⟨o,t,b,l,d,h,fun _ _ => noSplit,fun _ _ => noRule⟩

end F17.Layered.IteratorH
