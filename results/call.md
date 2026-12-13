# Verification of changed calls and the article

13 December 2026 · [issue 50](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/50) · [C042](../research/claims/C042.md) · [review](../reviews/call.md) · [Theorem 39](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a3704a0b69d6427080c7dc19da27f867f9526294/output/pdf/one-test.pdf#page=73)

## Separate evidence

- **Ordinary proof.** The [submitted argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a00ca119d10349c3dc8da27596d0dab94c0e334f/notes/child-transform.md) was checked against the two open equations and extended in Sections 87–90. The paper includes the invocation invariant and both relational transfers. The theorem restricts Q at one fixed N. The remaining handler case was reserved for separate [review](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/53).
- **Lean.** The [joint check](mixed.md) at [efd5e53](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/efd5e5345df4992741efbff814768cfe95a063bf) covers typing, a one-law control, the two head exclusions for s, and the contradiction at answer W in an arbitrary extra term context. This is partial coverage. See the [worker's earlier evidence](child-transform/README.md) for the 17 module results before root integration.
- **Program tests.** [E002](../experiments/records/E002.md) registers the released runner unchanged. I ran separate scratch copies with Python 3.12.5. All 84 expected outcomes agreed in both evaluators. The runs used 1,528 named contractions and 47,087 visits. Setting either limit to zero gave UNKNOWN. Requiring 85 checks gave FAIL. Reversing the bypass zero verdict gave FAIL at check 67. No bounded verdict proves an exclusion. The ordinary argument and Lean declarations use none of these outputs.

## Article

The [previous article](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf) and [editable source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/paper/one-test.tex) are pinned in the [earlier comparison](article.md). The new working paper adds Sections 86–90, Theorems 38–39, references and verification details. The Lean guide moves from p. 71 to [p. 80](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a3704a0b69d6427080c7dc19da27f867f9526294/output/pdf/one-test.pdf#page=80). The earlier theorem and section pages stay fixed. The abstract and the statement of what Theorem 37 alone left open were updated. All earlier declaration links and URL destinations remain. The new edition has 443 URL annotations. I checked the two new external sources directly and carried forward the [earlier check](article.md) of the other ten.

During drafting a replacement string damaged a local draft around a type variable. I rebuilt from the complete source fragments and corrected the temporary missing citation entries. A check of the guide also caught a reference to nextCut in the wrong module. It now points to [atSlot](../formal/FrontierResearch/MixedSelectors/Tags.lean) for the evaluation at an exact tag. Rendering and inspection covered all changed and new pages. The final 84-page A4 article compiled without warnings. A clean directory with just the source reproduced the PDF byte for byte under the [documented command](../README.md#build-the-working-paper), Tectonic 0.17.0, one worker, 120-second limit.

| File | SHA-256 |
| --- | --- |
| [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a3704a0b69d6427080c7dc19da27f867f9526294/paper/one-test.tex) | `072bf6a5ecaf177c1532be103c13acab39e0d398d7287695efa2f78f3bde5de9` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a3704a0b69d6427080c7dc19da27f867f9526294/output/pdf/one-test.pdf) | `e44030cfc23b18c29394ab811de42fc6f4088f967d513aa4250b19a56d2928c6` |

The [issue receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/50) records the exact integrated SHA, clean source checks, GitHub results and public readback. This release preserves authorship, files, branches and worktrees. No external submission.
