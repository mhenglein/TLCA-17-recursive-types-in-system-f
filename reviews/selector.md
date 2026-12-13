# Review of increasing unions at the selector

13 December 2026 · [issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) · [C041](../research/claims/C041.md)

## Definitions and proof

An independent Codex reader inspected [c8d586a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c8d586a384c058d3367e0e6d8bac7f5f6928dec9) and relevant imports against the original problem and source rule, without building Lean. The reader accepted the scoped result. [Interaction](../formal/FrontierResearch/Interaction/Live.lean) and [Law](../formal/FrontierResearch/Algebra/Law.lean) retain Y, g and p as open variables, with the map into the carrier and the actual recursive call. Both β and η rules for terms and types are present.

The reader checked [Chains](../formal/FrontierResearch/SelectorUnions/Chains.lean) for finite attainment, the coupled equations and stability of U. No arbitrary-union premise is needed. [Cut](../formal/FrontierResearch/SelectorUnions/Cut.lean) and [Recovery](../formal/FrontierResearch/SelectorUnions/Recovery.lean) include ground and partially applied observations. Agreement on closed inputs suffices since only those test the first predicate. The reader checked the transfer after the guard at N, unrestricted type instances, the unsafe compound example and both-sign controls.

The reader required the single possible component K, safety at negative binders and the full open rule to stay explicit. The result leaves arbitrary retractions and all carriers unresolved. See the integrator's [verification](../results/selector.md).

## First mathematical reading

The same [independent reader](negchoices.md#first-mathematical-reading) reconstructed the simultaneous lower and upper predicates, increasing approximations, policy restriction and accessible child. They found no counterexample. They requested two additions to Section 85.

1. Give the size and result of each observation, and explain partial applications. The text now gives the domain, codomain and size of ground, arrows and lists, then traces three applications and recovery through all three abstractions. Compare [Recovery](../formal/FrontierResearch/SelectorUnions/Recovery.lean).
2. Recover the ordinary selector condition at the guarded carrier. Test the same inputs x and y with the set of bottom, x, y enlarged separately by w and by the greatest value H. Since w differs from H, the intersection gives exactly the original set. This includes the case where one extra value was already in the set.

The integrator checked these additions against the proof. The independent first reading preceded them. No claim of an independent rereading of the new prose.
