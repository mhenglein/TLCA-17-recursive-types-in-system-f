# Review of the case test with several binders

13 December 2026 · [issue 29](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/29) · [proof 2eb3ab6](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2eb3ab62c3c3ced5af35be56dee9fe7d57915b42)

## Mathematical reconstruction

A fresh reader opened [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) before [the paper](../paper/one-test.tex). They read §§25-26 without Lean, starting with manuscript SHA-256 `108256ec191fe6457044d1c07d65971bce7ea2374dbd77ddcd5de2b58f755bb7`. They recovered the reduced tests, use of each private marker exactly once, the finite count on private spine choices, masking and descent. They found no counterexample. They requested six clarifications.

1. Both lists in the reflection argument must retain the fixed tags and term inputs of the failed test. Varying the tags could change the input relations. The revision fixes both entire lists.
2. At O the branch guard tests for the token of private tag 1. With the Section 25 policy the result test there is Q. All other allowed tags give bottom on both sides. At E the first input is ignored.
3. The reader questioned whether all candidates at the default tag would relate H to H. In general they do not. Restricting that policy would jeopardize the typing proof. The spine comparison uses only private indices with Q. At a local P the fresh candidate tests the ignored argument and cannot affect the result. This is the [body lemma](../formal/FrontierResearch/Markers/Shape.lean).
4. The [trace lemma](../formal/FrontierResearch/Markers/Trace.lean) now appears explicitly. Tests within arrow inputs are separate from spine choices. Positivity within each input permits dropping an unused tag.
5. Section 25 spells out the finite induction. At a fresh P binder the total test at zero implies every other domain test there. The result must be independent of that binder.
6. Section 26 defines each detector as a model value by induction on the spine. It checks a single token, treats every arrow argument uniformly and counts unused binders. The proof of distribution of application over intersection combines requests for the same result token. This gives the pointwise evaluation for any allowed list.

The reader rechecked §§25-26 in the revision prepared at `31e8b1abffc366f7ca4ecbe21efae5a9440af92c6431cfe3453a3538bfcc2a94` and found all six concerns resolved. Updating two links elsewhere gave `01e37107a1a1d669a832c717c0139885ba35f320d6a0191cf4e9ba9c90cb4cd2` with identical pages for these sections. The reader also requested the induction for detection across any number of binders. I added the variable, arrow and universal cases, checked them against [sees](../formal/FrontierResearch/Markers/Live.lean) and expanded the final use of a repeated row. The [final hashes](../results/markers.md) identify the integrator's revision. No outstanding dissent.

## Independent audit of the declarations

A separate reader checked the problem, [case assumptions](../formal/FrontierResearch/Stream/Case.lean), [shape](../formal/FrontierResearch/Markers/Shape.lean), [binary typing](../formal/FrontierResearch/Positions/Relation.lean), count, mask, comparison and descent. They confirmed the type quantifiers, closed programs, both open βη laws, unrestricted type applications and the orientation of the asymmetric policy. No mismatch in the claimed local theorem. The independent readers did not run the formal checks.

The auditor initially suggested that the proof did not need the zero equation. I traced [Markers.live](../formal/FrontierResearch/Markers/Live.lean) through [Raw.live, separate and first](../formal/FrontierResearch/Stream/Raw.lean). The auditor rechecked and withdrew the suggestion. The contradiction uses **both** equations and typing of all three terms. The [controls for the two laws](../formal/FrontierResearch/Positions/Bound.lean) also show why the stronger claim would fail.

## Source boundary

An additional [independent comparison](../research/approaches/A001.md) covered the newly recovered [1999 text](../sources/icfp99.md). The [G calculation](../sources/stream.md) applies because X is in two arrow domains. The source requires positivity. Earlier wording calling this strict positivity was wrong. Theorems 15-17 use the same case equations as before. The source specialization is an ordinary proof. The Lean proof starts at those equations. There is no claim of general nondefinability, a closed-data lower bound or priority.

[Verification](../results/markers.md) · [Statement](../research/claims/C023.md)
