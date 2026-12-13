# Independent readings of the finite instance argument

13 December 2026 · [issue 18](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/18) · [issue 19](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/19)

## Formal audit

The Lean reader inspected [04b15fd](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/04b15fda08e61813cfed12105147897b5b6c3a4b) without running a build. They found no material formal defect. They checked the domain sign reversal, index shifts under type abstraction, independent sign choices, the two distinguished relations, finiteness of the row lists, stability at fixed uniform types, and weakening at the application site. They confirmed that reflection uses the raw open equation and that the identity type changes its relation on adding the arrow test.

The reader flagged the explicit common list in the proof statement. At this commit, the step from two finite programs to such a list is an ordinary argument. [Issue 20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/20) takes up formal extraction. This restriction cannot be assumed for the decoder in C002 just because the original constructor and recursor obey it.

## Scope of the table counterexample

An independent exploration gave examples of duplicated inputs and discarded arguments with finite tables. Those examples rule out concluding growth from duplication or erasure alone. In the [control](../notes/instances.md), growth instead follows from the demand B → R in a second call using the same table. Only a constant number of entries is actually used. The claim concerns total availability of all projections. A separate exploratory reading of demand propagation was stopped without a verdict.

## Mathematical reading and response

A fresh reader started with Problem 17, then read the paper at [f455c8a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f455c8a4bc1122785de410abe7b14a7bf6cb0ba8) without opening Lean. The TeX SHA-256 was `27692c04aac183c984a1f13a61dd47d5d08292d48719de00a509f49c30b649ba`. They reconstructed the argument but judged the written proof insufficiently self-contained. They raised two substantive questions.

1. Section 7 treats a restricted family. Why should its masking argument apply to an arbitrary T, for example a universal with a more complicated body? The revised Section 11 uses one relation at the whole T and no mask. The guard returns the payload directly at one tag. Typing the decoder reflects relatedness, so descent separates every earlier and later pair.
2. Substitution in conversion could create new instances. Why does the list suffice? Section 11 now says where the list is used. The type interpretation commutes with substitution by induction on the body. Section 4 gives a separate interpretation of raw terms independent of the list. Only the original programs need the restricted typing argument. A fixed argument may refer to the programs' free parameters, with indices shifted under any local type abstractions.

The reader also checked the ordinary [shared table example](../notes/instances.md), including its open reduction, both live calls and the truncated calculation with defaults. The example only refutes the demand for every projection. This reader reviewed the earlier paper. A separate [fresh reading](algebra.md) covers the revised argument. The [list extraction](../formal/FrontierResearch/Algebra/Collect.lean) requested in formal review is now checked in Lean.
