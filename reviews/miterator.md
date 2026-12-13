# Independent checks of the Mendler iterator result

13 December 2026 · [issue 25](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/25) · [proof f42fefe](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f42fefef2555c80c64789f914a94700364d203e0)

## Paper review

A fresh reader read [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) first and the [paper](../paper/one-test.tex) next, without opening Lean. The reader reconstructed the necessary left inverse, the two transfer directions, and why negative use of X makes it enough to use the largest relation respected by the input functions. Both examples and the scope of the theorem checked out. The reader identified five steps that needed clarification in Sections 19 and 20.

- The function is applied to tag 0, so the value being tested stays fixed as the candidate varies.
- Lemma 3 assumes a different policy. The revision uses only its three operations on rows. A new induction admits arbitrary uniform assignments, including enlarged parameters in the tail.
- The inverse image is defined on all raw tuples and always includes the bottom pair in the first two places. Only the comparison with an arbitrary candidate is restricted to closed inputs.
- Each assignment in the counting induction ignores the last two places. The result keeps this property. At tag 0 the initial quantifier really ranges over **all** candidates. The [elimination argument](../formal/FrontierResearch/MIterator/Inverse.lean) reduces these to one such lift per pair of functions.
- The new binder occurs only negatively, so the positive result spine reaches the answer by arrows and P. The revision spells out success and failure along it. The [Lean proof](../formal/FrontierResearch/MIterator/Bound.lean) of the last step works at any universal along the spine.

The original manuscript SHA-256 was `085d62ca1f8e36eb8d74eda0993279a99ceb0dcf4dff84bd77754a15fe6120c5`. The revised manuscript SHA-256 is `cacb0139b7bc81722a9438f0523d2a20f04ec979be8319562b61993bebb0183a`. The paper reader checked this revision, found all five concerns substantially addressed and reported no remaining sign error. The reader would welcome more detail at P. There the antecedent is just closedness on both sides, a Cartesian product. Evaluate at the same fixed tag on each side, quantify independently over those arguments, and intersect over the four tags. This is [polyCount](../formal/FrontierResearch/MIterator/Count.lean).

## Definitions review

A separate reviewer checked the original problem, the [published iterator](https://www2.tcs.ifi.lmu.de/~abel/tcs04.pdf#page=27), the [source distinction](../sources/mendler.md), the seven [MIterator files](../formal/FrontierResearch/MIterator), the [shared mask argument](../formal/FrontierResearch/Fibre/Window.lean) and the five new [public statements](../formal/FrontierResearch.lean). The reviewer confirmed the indices of X and A, the weakening of B, both sign conditions, the independent functions and unused coordinates, the preservation of the old mask theorem and unrestricted instantiation for the proposed maps.

The reviewer requested explicit dependence on both variables in F(X,A) and the final spine hypothesis. Section 19 and [C020](../research/claims/C020.md) give both. The proof revision preceded the record, index, review and [check evidence](../results/miterator.md). Those are included in the documentation revision. Neither reader ran a build. The integrator checked the formal revision in a fresh checkout.

## Limits

The known iterator passes its own open equation. Its algebra lacks the map back to the carrier required by the recursive rule. The impossibility concerns all constructor and decoder pairs at the specified carriers with the embedding still fixed at P. It does not establish nonexistence at arbitrary T. The two sign controls refute extensions of particular proof steps. These are local independent reviews, with no external endorsement.
