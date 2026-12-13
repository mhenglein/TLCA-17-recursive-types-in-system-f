# Independent readings of the finite instance argument

13 December 2026 · [issue 18](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/18) · [issue 19](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/19)

## Formal audit

The Lean reader inspected [04b15fd](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/04b15fda08e61813cfed12105147897b5b6c3a4b) without running a build. They found no material formal defect. They checked the domain sign reversal, index shifts under type abstraction, independent sign choices, the two distinguished relations, finiteness of the row lists, stability at fixed uniform types, and weakening at the application site. They confirmed that reflection uses the raw open equation and that the identity type changes its relation on adding the arrow test.

The reader flagged the explicit common list in the proof statement. At this commit, the step from two finite programs to such a list is an ordinary argument. [Issue 20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/20) takes up formal extraction. This restriction cannot be assumed for the decoder in C002 just because the original constructor and recursor obey it.

## Scope of the table counterexample

An independent exploration gave examples of duplicated inputs and discarded arguments with finite tables. Those examples rule out concluding growth from duplication or erasure alone. In the [control](../notes/instances.md), growth instead follows from the demand B → R in a second call using the same table. Only a constant number of entries is actually used. The claim concerns total availability of all projections. A separate exploratory reading of demand propagation was stopped without a verdict.
