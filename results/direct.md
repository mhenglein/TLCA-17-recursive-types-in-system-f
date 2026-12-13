# Verification of the word argument and working paper

13 December 2026 · [C044](../research/claims/C044.md) · [review](../reviews/direct.md) · [issue 53](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/53) · [issue 57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57)

## What was checked

The [proof and examples](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/58ca146c276f8ede4ba3653db2493dbc70926feb/results/child-transform/direct-call.md) concern a fixed N(W). I checked the special answer E, the two variable equations, the arbitrary hidden type in a handler application and the scope of p in the final comparison. The [review](../reviews/direct.md) lists the objections and responses. The [joint Lean check](selectors.md) at [22fcaa9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22fcaa9f167f2e02fa0300b1884f991b721cdff5) includes the following.

- Direct typing and conversion for Q and d, and the two other head exclusions for s.
- `Tests.Model.sameHandler` in [DirectCall](../formal/FrontierResearch/ChildTransform/DirectCall.lean). Given `Facts`, `Transfers` and `Outer`, it supplies two answers of the same handler, one using a fresh index. The abstract control satisfies all three hypotheses. The concrete normal-form facts and transfers for System F are on paper.
- [The word obstruction](../formal/FrontierResearch/ChildTransform/Point.lean) is checked with arbitrary extra term variables. The two binary comparisons connecting the new argument to this endpoint remain outside Lean.

I repeated [E003](../experiments/records/E003.md) in isolated copies with Python 3.12.5. Both heads and all 63 comparisons passed with 1,051 contractions and 30,122 visits. Zeroing either bound separately produced UNKNOWN. Demanding 64 checks produced FAIL. Requiring the identity bypass to satisfy the zero equation produced FAIL at 58 checks. Replacing the inner handler call by the supplied function applied directly produced FAIL at the first head check. The [worker record](child-transform/direct-call.md) includes the hashes. These tests establish no universal conclusion.

## Publication

The [previous 84-page PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a3704a0b69d6427080c7dc19da27f867f9526294/output/pdf/one-test.pdf) and [source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a3704a0b69d6427080c7dc19da27f867f9526294/paper/one-test.tex) are pinned in [the earlier verification](call.md). The updated article adds Sections 91–93 and Theorems 40–41. Earlier theorem pages and all 300 previous URL targets remain. The Lean guide moves to [Section 94, p. 85](../output/pdf/one-test.pdf#page=85). Of the 313 distinct targets, the 12 external sources are unchanged from [that check](call.md). The document contains 463 URL annotations. The comparison includes the revised abstract, references to the verification section, conclusion of Section 90, new sections and verification guide. I checked the four nonliteral names in the guide against the declarations. Two are qualified by their enclosing namespaces in DirectCall, one is Iso.paired and the semantic counterexample links to Tags.Boundary.counterexample.

The first revised proof produced a 16-point overfull line at a list of protected terms. Allowing breaks between the terms fixed it. The final 90-page A4 edition compiled without warnings. I inspected pages 1, 73 and 79–90, the changed or added pages. A clean directory containing only the source reproduced the PDF byte for byte with the [documented command](../README.md#build-the-working-paper), Tectonic 0.17.0, one worker and a 120-second bound.

| File | SHA-256 |
| --- | --- |
| [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022/paper/one-test.tex) | `f5133dded537f37818ab662a544b871c3a4fb1f4527b3792936d13f0e7a50720` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022/output/pdf/one-test.pdf) | `bec3cc4a6795020a6e1520a5a80fb0301f6193e5ea80cd867741ba8957802863` |

The GitHub issues above carry the integration receipts for this edition.

In an earlier clean source reproduction at [df44d70](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/df44d701fe350336e5bd58aeb466b1af4b6613a1), all 35 repository tests and 43, 84 and 63 checks in E001–E003 passed. Receipt SHA-256 `765821f832aea9d946b4543c279236b49d50ed6956cebf5cb25c236798ef2915`. The receipt lists 653 files. Its formal field is NOT_RUN. The [separate fresh Lean check](selectors.md) covers the identical proof tree. The issue receipts identify the final revision after recording the independent readings and extending the explicit list of substitutions on p. 85.
