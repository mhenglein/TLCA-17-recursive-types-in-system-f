# Review of stacked tests

14 December 2026 · 17-ARBITRARY · [C112](../research/claims/C112.md)

Two independent falsification attempts found open counterexamples to the first proposed induction, one with ∀B.B→Y and one with ∀B.Y→B. The former is now in Lean. A separate readback of the interpretation, typing, conversion, two-sided probe, pointer theorem and jump argument found no soundness problem. It emphasized the direction of exchange in the rectangle, isolated inputs for top reflection and the difference between Trace and route. The author checked the final tests on the two packages and the exports. No external review or priority claim.

1. A row has a component for every natural number. Each application uses only a prefix, supplied highest first. Arbitrary tails are harmless by the prefix lemma. Whole membership includes the tests at **all** shorter prefixes, not just the next one. Full arrow arguments must be valid rows even where a prefix would suffice.
2. A compound type has the default tag. Arbitrary predicate trees are allowed there, so even a quantified type containing T can be supplied. At a nonempty address the private tag projects to zero in the tested prefix. This projection argument needs the path length bound. The inverse is used on a variable with its full environment. At isolated inputs the lower components pass by the encoder's typing, with no strictness assumption on the encoder.
3. Reflection uses an arbitrary split. The use of the first map in detects requires a constant top graph on **any** closed member of T. It is legal over bottom below, with two weakening steps and the default tag. The negation of the two inclusions is equivalent to acceptance of the probe. The all-false tree ensures the value to be excluded next is nonbottom.
4. The trace uses height n > m d(T). Jumps of length zero are allowed and cost a domain step. Every application in the inductive trace has an actual permitted input. For the weakened conclusion use m+1 to guarantee length at least two at the last step. The projections use the actual and the complementary paths. In the opposite row the assignment is exchanged, which is essential for the stated result.
5. The bare route can occur at a type with no split. The reader controls concern route alone. They give no reason to assume a common encoder. The C110 and C111 conclusions remain unchanged. No earlier result is used as a claim of sufficient conditions for a split.

[Plan, failure and corrected results](../notes/swapped-models.md) · [Evidence](../results/arbitrary-carrier/checks.md)
