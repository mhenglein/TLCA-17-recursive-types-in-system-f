# Integrated retractions and carrier checks

13 December 2026 · [proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f1aac283006f16cfee9333d69a78fe5b363fbfde) · [review](../reviews/retractions.md) · [release record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64)

This is the record for [1974921](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/19749217e30aac46cc456e432fa36b91ec112d46). [Later proof and experiment checks](recursive-call.md) are separate.

## What was checked

The combined proof includes the [pinned handoffs](../reviews/parallel-integration.md), [C046](../research/claims/C046.md) through [C053](../research/claims/C053.md) at their stated scopes, and all earlier root imports. The [short paper](../paper/open-retractions.tex) separates ordinary results from the checked instances. Partial coverage includes the general prefix calculation, the assembly argument for shared inputs and the syntactic proposals. There is no theorem deciding TLCA 17.

### Lean

For a standalone check, run `LEAN_NUM_THREADS=1 ./formal/check.sh` from the repository root with Lean 4.33.1 and Python 3.11 or later. The root has no external proof dependency. See [the proof guide](../formal/README.md) for the declaration map.

For this integration a clean local clone at `f1aac283006f16cfee9333d69a78fe5b363fbfde` used a previously populated Lake build directory for unchanged modules. With one thread, `lake build +FrontierResearch` completed successfully (397 jobs). From `formal/`, `lake env lean AxiomAudit.lean` produced the exact [inventory](../formal/audit.json) for all 271 names, including the 30 new public results. The sets were as follows.

| Axioms | Count |
| --- | ---: |
| None | 2 |
| propext | 12 |
| propext, Quot.sound | 25 |
| propext, Quot.sound, Classical.choice | 232 |

No `sorryAx` occurs. `lake env leanchecker --fresh FrontierResearch` replayed the root and imports successfully, ending at 20:53:48 UTC. The axiom output had SHA-256 `99dd2439afb790787d27a0d91cb5d26ef35062dbd23c89e8fd61e917f7ba538f`. Fresh replay checks compiled declarations. It does not rebuild all sources.

An earlier run at [b354ff2](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b354ff28daf3f96a5cfaffd2a637d6e0c20de9fd) built and audited 259 names. I stopped its superseded non-fresh pass when adding the remaining handoffs. This is not a second replay result. The initial audit estimate for `h_zero_control` included choice. The proof needed only propext and Quot.sound. The final manifest records exactly those two.

### Papers

I rebuilt each of the [short article](../output/pdf/open-retractions.pdf) and [detailed article](../output/pdf/one-test.pdf) in an empty directory with only its own tracked TeX source. The [documented Tectonic commands](../README.md#build-the-working-paper) used version 0.17.0 and the local package cache. Both binaries matched the staged PDFs byte for byte. Both articles use A4, 11 pt Latin Modern and 3 cm margins. The short article has six pages. The detailed article keeps the existing URL and 90 pages.

```text
c9df1734a15ef0034ebf7c0692559f714e528663628b8f5485b8782b222cb9bb  paper/one-test.tex
859336278ec410e87ea0edfbc7dff70fd8de115b4bdf8108a31d8484344e6172  output/pdf/one-test.pdf
de6a83fba053b2545e64d65a8d4bf21175ada5040b42330ff8ade70de415f1b8  paper/open-retractions.tex
522e03daff2183b24805a770511af7bb4acb626d544411a8885b5252c7d46136  output/pdf/open-retractions.pdf
```

I inspected all six short pages and the changed detailed pages 1, 2, 20, 27, 29 and 65. Relative to [the previous edition](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022/output/pdf/one-test.pdf), all 155 labels kept their page numbers and all 313 distinct external link targets in that PDF remained present. The detailed article now has 318 distinct targets. The two PDFs contain 496 URL annotations, including 469 project paths. I resolved those paths and checked the local Markdown links, page anchors and pinned editions. I checked the Lean links including module names, abbreviated names and the semantic example.

Of 18 distinct external addresses after stripping page fragments, 16 returned HTTP 200. Two ACM DOIs redirected to pages returning HTTP 403 here. Crossref confirmed [Bruce and Longo](https://api.crossref.org/works/10.1145/22145.22175) and [Spławski and Urzyczyn](https://api.crossref.org/works/10.1145/317636.317789). This checks the citation identifiers. [Source notes](../sources/retractions.md) distinguish accessible texts from indirect citations.

### Clean repository check

At [dd5d3c1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/dd5d3c1689b9b59b24a6141e17ac6b0afde6e418), `python3.12 scripts/reproduce.py --output <empty-output-directory>` from a clean checkout passed using Python 3.12.5. It recorded 756 source hashes, 35 infrastructure tests and all [43](../experiments/records/E001.md), [84](../experiments/records/E002.md) and [63](../experiments/records/E003.md) example checks. The local receipt had SHA-256 `4a439067df06f974d0c5422db15862e68ccacf6edebe747a5d9a4514bf76f6ce`. The receipt's formal field is `NOT_RUN`. The independent Lean check above used the same formal sources. The only change after the clean article check is this record.

[Issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the final main revision, GitHub readback, CI and later handoffs.
