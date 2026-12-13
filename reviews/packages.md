# Review of the reader and call

13 December 2026 · [issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) · [C040](../research/claims/C040.md) · [Theorem 35](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/output/pdf/one-test.pdf#page=76)

Two independent internal Codex readers worked read-only. Their source reviews are distinct from the [kernel replay](../results/packages.md). The [first reader](components.md) started with the original question and paper before opening Lean.

## Disputed type of the builder

The reader reconstructed the three tests, finite row argument and signal argument, then initially rejected part 3. The objection was that p produces a handler for Q, so the successor must return N(Q). On reconsideration the reader at first retained this objection, proposing a different-type reading. This would also have changed the signal test.

The outer binder is k:J(W,A). Only the intermediate result p[A] b k has type J(Q,A). Applying it at N to the call, the reader and the child returns A. Abstracting over the original k, b and A gives N(W). After checking [relayTyped and noRelay](../formal/FrontierResearch/PositiveEncoding/Relay.lean) the reader withdrew the objection and confirmed **Case N N**. Section 76 now includes the derivation. Section 80 separately changes types on purpose.

The reader also pressed for the relation on the hidden type. In Section 78 there are just two pairs to check at X. The full relation at N justifies typing of d on each child separately. It is not the relation assigned to the hidden X in the separating argument. In Section 79, s has type N→N and the reader type Q is absent from the statement. The revision explains why all instances are licensed, why the children and handlers pass and why applying a nonempty closed value to the greatest value detects nonemptiness.

## Independent check against definitions

A separate reader checked [the released source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b6dc2e125a547758e3f9fd85111c8e32d5ca61f7), [the rule comparison](../sources/stream.md), [C021](../research/claims/C021.md), [C022](../research/claims/C022.md) and the actual relations and programs. The reader accepted separation, repetition of two reader observations and the five-coordinate argument. The sixth coordinate is unused. The raw projection in Section 80 is an application of congruence in the metaproof only.

- The shorthand “C021 successor” in the [signal header](../formal/FrontierResearch/PositiveEncoding/Signal.lean) could be misread as requiring only Next. C021 requires both laws. The identity builder passes Next and signals for every handler. It defeats that stronger assertion. The [note](../notes/positive-encoding.md), [formal guide](../formal/README.md) and receipt make the premise explicit.
- The negative result for arbitrary builders assumes the exact supplied call and a closed separate reader at the listed grammar. It excludes no other successor without a further argument.
- The unversioned Python command failed at pattern matching with local Python 3.9.6. The instructions now specify Python 3.12. The reader checked 43 outcomes with 3.12 and 3.13. [E001](../experiments/records/E001.md) preserves them in the repository runner.

These exclusions leave open a more general program that can change the call according to the actual child. The different-type construction is an ordinary argument and the program checks have finite scope.

The first reader checked the revised paper at SHA-256 `2f3480688895ce8de253f5af251eb5e96dbf3c67da9506ef291b178a9b298bdb` and reported no remaining mathematical issue. One optional wording comment remained about the two-pair test. Section 78 assigns that relation to the hidden X in a semantic handler test. The source type application [N] keeps its usual fixed interpretation.

The source reader then checked the revised SHA, the seven exports, C040 and E001. The reader accepted the typing and proof, independently confirmed that part 3 keeps N(W) and noted that the supporting files and public commit had not yet appeared at the time of inspection. Integration supplies the linked results and reviews. The issue tracks public readback.
