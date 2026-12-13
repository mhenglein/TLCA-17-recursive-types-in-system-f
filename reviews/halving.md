# Independent readings of the single-instance test

13 December 2026 · [issue 22](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/22)

## Paper first

The [paper reader](rectangles.md) read the original question before the paper and did not consult Lean or notes. They reconstructed both tag lookups, preservation on arbitrary tuples, the step starting at (0,0), the two projections, and the base case distinguishing zero and one.

They objected that projection from four coordinates cannot justify finite rows for arbitrary four-place candidates. The objection is valid. The general numerical statement only uses the minimum at zero and availability of the two private tags. The count from Section 15 applies to the special case in which **every** candidate ignores the last two positions and comes from the indicated family of binary relations. Section 16 now separates the theorem from that corollary. Section 15 proves the projection by induction, including both directions at arrows. The reader confirmed the distinction in the revised manuscript with TeX SHA-256 `1a34551ce1f89775abe7f702182f16025477ae3a082fbaf7b9833157b7f2f214` and reported no remaining blocking issue.

## Lean and definitions

A separate reader checked [the proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/5057a82639a90de82ea186bff37e511e1c7cde87) against [the plan](../notes/halving.md) and read the last four [public declarations](../formal/FrontierResearch.lean). This static review was independent of [execution](../results/halving.md).

The reader confirmed the assumption on just three tags, arbitrary other choices, one closed application in J, preservation by the semantic functions, the floor and ceiling descent and the precise negative result. The pairing and update functions are semantic values. Requiring System F terms to denote them would change the proof. The reader requested an explicit identification of M and the scope of the positive control. M is [`Instances.least`](../formal/FrontierResearch/Instances/Table.lean). The policy [`Fibre.policy True`](../formal/FrontierResearch/Fibre/Body.lean) admits all candidates at tag 0 and restricts the other tags. No all-tags completeness is claimed.

A preliminary search considered a tuple differing only in its fourth place. That cannot challenge the binder lemma used in Section 14, since the latter concerns binary relations depending on the first two places. The actual failure here uses the binary relation of the **closed type** P(N). [C018](../research/claims/C018.md) does not imply failure of the embedding, failure of J in every policy or any limit on ordinary System F typing.
