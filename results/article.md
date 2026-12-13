# Article and combined verification

13 December 2026 · [issue 51](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/51) · [previous public main](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/deff940ad87dfbfa9c63485da4499af9533a0584) · [working paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf) · [editable source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/paper/one-test.tex)

## Proof inputs

Session 17-AV used codex/tlca-17-article from deff940. The two released heads were [9ab9bb5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9ab9bb573cb9503bed5710848ceddc6aeda2771d) and [c8d586a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c8d586a384c058d3367e0e6d8bac7f5f6928dec9). Separate merges kept the submitted files unchanged. The [public exports and audit](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0c07e4f3ae0eb7d0a75dca3ca1e3aedead8d4fa6) add seven entries for [negative choices](negchoices.md) and nine for the [two-input selector](selector.md). The original array statements now quantify over the extended grammar. No change to [the problem](../research/problem.md).

On an independent clean clone of `0c07e4f3ae0eb7d0a75dca3ca1e3aedead8d4fa6`, `LEAN_NUM_THREADS=1 ./formal/check.sh` passed with Lean 4.33.1. All 206 exact axiom sets matched. Kernel replay of the root and fresh replay of the root and all imports passed. The run lasted from 18:31:08 to 18:39:02 UTC. This result concerns the named statements. The original question of a general compositional interpretation remains open.

## Comparing the editions

The prior [80-page edition](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/output/pdf/one-test.pdf) and its [source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/paper/one-test.tex) are preserved in Git. For layout I compared the article sources for [TLCA 9](https://github.com/mhenglein/TLCA-9-normalization-in-pure-type-systems/blob/e5ab0801aa6352ce37ae48ee7c0a86054cc9b1fc/paper/normalization.tex) and [TLCA 26](https://github.com/mhenglein/TLCA-26-decreasing-measures/blob/02abefe8507a1898d22293f997f02070dfcf3ccf/paper/paper.tex). The [review](../reviews/article.md) covers this conversion. No branch, worktree or file was removed. The sole paper remains at the same two paths.

- Replaced recurring report banners and page breaks by an A4 article with 11 pt Latin Modern, 3 cm margins, numbered sections, theorems and key equations, proof environments and a separate Lean verification section. The original title, date, authorship, credits and bibliography remain. The script for comparison was local. It did not generate the published article at build time.
- Compared the mathematical text from the opening question through Section 80 after normalizing formatting, heading and theorem environments, citations, two internal page references changed to sections and the new abstract sentences. The ordered text including formulas matched in 184,734 non-space characters. The 54 detached declaration guides were checked separately in the verification section. The bibliography matched after citation normalization. Theorems 4–6 remain consequences in Section 7 with their earlier proof link.
- All 375 original Lean reference calls and prior explicit destinations survived. The earlier PDF has 275 distinct URL targets. The revised PDF keeps them all. Line wrapping can split a single link into several annotations. The new count is 420, including 409 within this repository. All ten distinct external destinations returned HTTP 200. Web preview errors for individual PDFs were checked by a direct request.
- The [standalone command](../README.md#build-the-working-paper) requires Tectonic 0.17.0. The first local test used an unsupported singular log option. Another cached test needed an unavailable bold italic face, resolved by an upright bold lead-in. I fixed a repeated label, equation and declaration line widths, and short lines at page breaks. The final 75-page rendering had no warnings. A fresh directory containing just the source reproduced it byte for byte using a 120-second limit. Poppler identified A4 and embedded Latin Modern. I inspected the pages, including the new proofs and final references.

| File | SHA-256 |
| --- | --- |
| [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/paper/one-test.tex) | `513650c20e7f500dc36565af4764ec10df94758a28796d0b0439fde87230d043` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf) | `9fc501021e9675b65e46db57efea26063b6e74e5ea84b39fc97e59a1184f8280` |

## Page guide

The table maps each former page to the new opening page of the corresponding section. Former page 2 includes Sections 2 and 3, former pages 3 and 4 are Section 4. Its continuation can begin on the same new page. Theorem 35 starts on p. 62 after the introduction to Section 76. The earlier guide and references on page 2 now appear in the verification section and bibliography.

| Old | New | Old | New | Old | New | Old | New | Old | New |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 1 | 17 | 16 | 33 | 29 | 49 | 42 | 65 | 54 |
| 2 | 2 | 18 | 16 | 34 | 30 | 50 | 43 | 66 | 54 |
| 3 | 3 | 19 | 17 | 35 | 30 | 51 | 43 | 67 | 55 |
| 4 | 3 | 20 | 18 | 36 | 31 | 52 | 44 | 68 | 56 |
| 5 | 4 | 21 | 19 | 37 | 32 | 53 | 45 | 69 | 57 |
| 6 | 5 | 22 | 20 | 38 | 33 | 54 | 45 | 70 | 57 |
| 7 | 6 | 23 | 20 | 39 | 34 | 55 | 46 | 71 | 58 |
| 8 | 7 | 24 | 21 | 40 | 34 | 56 | 47 | 72 | 59 |
| 9 | 8 | 25 | 22 | 41 | 35 | 57 | 47 | 73 | 59 |
| 10 | 9 | 26 | 23 | 42 | 36 | 58 | 48 | 74 | 60 |
| 11 | 10 | 27 | 24 | 43 | 37 | 59 | 49 | 75 | 61 |
| 12 | 11 | 28 | 25 | 44 | 38 | 60 | 50 | 76 | 61 |
| 13 | 12 | 29 | 25 | 45 | 39 | 61 | 51 | 77 | 62 |
| 14 | 13 | 30 | 26 | 46 | 39 | 62 | 51 | 78 | 63 |
| 15 | 13 | 31 | 27 | 47 | 40 | 63 | 52 | 79 | 64 |
| 16 | 15 | 32 | 28 | 48 | 41 | 64 | 53 | 80 | 65 |

The additions start with [Section 81](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf#page=65) and [Section 84](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf#page=68). The [Lean guide](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf#page=71) starts on p. 71. Current links use these pages. Historical evidence with earlier page counts or file hashes now points to the corresponding edition.

The [public receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/51) records the exact main SHA, final checks and remote readback. Follow-up issues [50](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/50) and [52](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/52) have independent handoffs. No claim about them is part of this release.
