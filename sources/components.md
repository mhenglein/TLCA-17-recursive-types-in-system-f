# Closed components and invariant predicates

13 December 2026 · [issue 46](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/46) · [Theorem 34](../output/pdf/one-test.pdf#page=70)

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about recursive types. Theorem 34 uses the recursion rule of [Mendler 1987, Figure 3.1](mendler.md) and [Spławski and Urzyczyn 1999, §2.5](icfp99.md). It retains the identity and recursive call on an open input at a fresh result type. The extra conditions concern the representation N, including its own subtree occurrences. The source positivity condition is on a different type, the operator body F(X). See the [earlier rule comparison](diagonal.md). A one-sided retraction alone would not supply these hypotheses.

## Related method

Andrew M. Pitts, [Relational Properties of Domains](https://www.cl.cam.ac.uk/~amp12/papers/relpod/relpod.pdf), *Information and Computation* 127 (1996), 66–90. [Theorem 4.16, pp. 77–78](https://www.cl.cam.ac.uk/~amp12/papers/relpod/relpod.pdf#page=12) treats existence of an invariant relation for a locally continuous functor of mixed variance with an admissible relational action on the minimal invariant. It assumes inverse images and intersections in the relational structure. The proof handles the opposite directions of inclusion by working with a pair. Those earlier ideas have a broader domain-theoretic setting.

The proof here uses a concrete pair of predicates for one tag in a token model. [Interval](../formal/FrontierResearch/ProperSubtree/Interval.lean) proves the order and union facts directly. [Approx](../formal/FrontierResearch/ProperSubtree/Approx.lean) specifies which tag to approximate and a depth for each token. [Identity](../formal/FrontierResearch/ProperSubtree/Identity.lean) only requires agreement on closed inputs. We do not assume the hypotheses of Pitts’s theorem for the arbitrary candidate policies in this project. In particular, the selector counterexample concerns arbitrary unions, a stronger closure requirement than closure under increasing sequences.

## Discovery limits

I revisited the original problem entry, searched by Mendler, polymorphic retractions, βη, System F and current preprints, and checked the [OpenTCS entry](https://opentcs.cc/problems/recursive-types-in-system-f/). That entry explicitly relies on the 2014 snapshot. It is not an independent current status check. I found no verified settlement of the original question. See [earlier search limits](README.md). The comparison to Pitts concerns a proof method only. No claim of priority.
