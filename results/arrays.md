# Verification of the mixed test

13 December 2026 · [issue 45](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/45) · [C037](../research/claims/C037.md) · [review](../reviews/arrays.md)

[Proof commit 02bc563](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/02bc563307a9632882af041415c7dfa36efeb7ca) passed `LEAN_NUM_THREADS=1 ./formal/check.sh` in a clean clone made with `git clone --no-local --single-branch`. Lean 4.33.1 built the project, audited all 170 exports against [the inventory](../formal/audit.json), replayed the root and ran `leanchecker --fresh FrontierResearch` including its imports. The clone stayed clean. See [the replay receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/45#issuecomment-7676040485). These are the twelve additions.

| Export | Axioms |
| --- | --- |
| `arrays_mixed` | none |
| `arrays_coverage` | propext |
| `arrays_moving`, `arrays_identity` | propext, Quot.sound |
| `arrays_uniform`, `arrays_typing`, `arrays_comparison`, `arrays_budget` | propext, Classical.choice, Quot.sound |
| `arrays_common`, `arrays_missing`, `arrays_exclusion`, `arrays_inhabited` | propext, Classical.choice, Quot.sound |

The [exclusion](../formal/FrontierResearch/Arrays/Exclusion.lean) assumes just the two closed typing judgments. It refutes the [raw open computation](../formal/FrontierResearch/Algebra/Law.lean) for every list. The [coverage controls](../formal/FrontierResearch/Arrays/Control.lean) compare representation types by literal equality for both earlier grammars. The same file gives inhabitants when F(X)=X and checks the displayed mixed case. The [moving example](../formal/FrontierResearch/Arrays/Uniform.lean) explains why testing only fixed choices would be inadequate. No program size bound or external computation is assumed.

I checked the [build command](../README.md#build-the-working-paper) in a fresh directory with just the editable source and empty output directory. Tectonic 0.17.0 had a 120-second timeout. The 69-page PDF matched byte for byte, with no typesetting warnings. I inspected the title page and pp. 65–69. All 26 new links point to named Lean declarations. The 328 links to files in the repository resolve. The ten external PDF links were unchanged.

| File | SHA-256 |
| --- | --- |
| [Lean exports](../formal/FrontierResearch.lean) | `4fa835506cebb6ef4b320339faefc7b5f50b0fef2c9e83bcc471b9078bd1cc0f` |
| [Axiom inventory](../formal/audit.json) | `d5f249db04515b582157fc118778fe9c3d98c59acc542d12c1a301b17a5cf9ba` |
| [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/5782edf3641cb46838b91ddbb5c8b2648a416f23/paper/one-test.tex) | `b6943b96c5d71faf7b44363bb66514f54a7c8830a641c1d2acbf180ea6915cc7` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/5782edf3641cb46838b91ddbb5c8b2648a416f23/output/pdf/one-test.pdf) | `0ba03790a8ef3fa6357054c1333652fff9e03232d2bba97a5ece22c2cacc28e2` |

[Issue 45](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/45) records integration, the public main revision and checks. This receipt covers Theorem 33. It establishes neither priority nor a general resolution.
