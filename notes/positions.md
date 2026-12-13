# 17-AB | 2026-12-13 | Case analysis at a single type

[Issue 28](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/28) depends on [the open case equations](../research/claims/C021.md), [finite rows](../research/claims/C013.md) and [the source specialization](../sources/stream.md). One writer on `codex/tlca-17-positions` from 51041ed2fc21135cd37cdb888dbcb9a9eaa8c1dc.

**Test.** Can some other closed successor, zero and case program work on the Church numeral type? Try all N = ∀A.U where U uses A, arrows and P, ending at A. The programs themselves may use every System F type.

1. Compare a baseline relation with a stronger one. At the empty tag allow every binary candidate containing the bottom pair. At the greatest tag allow the total relation. In the stronger test also compare emptiness there. Check the typing theorem with arbitrary instantiations.
2. At the greatest tag and the emptiness candidate the body U should have finitely many rows. At the total candidate it should accept everything. Extra quantifiers in P must not distinguish the two tests on the body.
3. Mask a raw value so it answers only at the greatest of these two tags. Apply the successor and read at the greatest tag. C021 forces a nonempty result even from bottom. Repeat with a fresh mask every time.
4. If two results are related, recover the same relation on their predecessors by feeding suitable raw functions into the open case law. Collect observations as lists of arguments ending in an emptiness test. Check finiteness and closure of each function. A repeated row on the orbit would now force an empty successor.
5. Check each law separately at the same closed type. Keep the unequal-type control from C021. Stop the conclusion at the proved grammar. In particular, a binder that retains its own variable may destroy the row count.

**Outcome.** The plan works with a raw test on the single token `ground`. The case law for successors reflects the relation, while the law for zero forces every step to be nonempty. See [the orbit proof](../formal/FrontierResearch/Positions/Bound.lean). The separate controls use identity for the step and two different case programs. Allowing a binder such as the one inside `∀A.(N → A) → A` with N the Church type is outside this induction. It would require correlating the tests on an impredicative argument with the final bit. The proof does not show that all such relations have finitely many rows.
