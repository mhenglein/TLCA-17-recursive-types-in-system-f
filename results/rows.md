# Verification of the simultaneous test

13 December 2026 · [issue 42](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/42) · [C035](../research/claims/C035.md) · [review](../reviews/rows.md)

At [463430d](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/463430dc84df58ef94716f40be1837462657833e), a clean single-branch clone made with `git clone --no-local` passed `LEAN_NUM_THREADS=2 ./formal/check.sh`. Lean 4.33.1 checked the 148 exported declarations with exact axioms, replayed the kernel check and ran `leanchecker --fresh FrontierResearch` on the root and all imports. The checkout remained clean. These are the new entries.

| Export | Axioms |
| --- | --- |
| `rows_count`, `rows_higher` | propext, Quot.sound |
| `rows_typing`, `rows_spare`, `rows_replies`, `rows_exclusion`, `rows_inhabited`, `rows_unary` | propext, Classical.choice, Quot.sound |

The last [constructor and recursor test](../formal/FrontierResearch/Rows/Exclusion.lean) assumes only their typing derivations and refutes the [open law](../research/claims/C031.md). It discharges policy, shape, membership, observation and substitution conditions. The general [positive control](../formal/FrontierResearch/Rows/Control.lean) supplies inhabitants at the identity operator. It covers, for example, the empty list and the two-function example on p. 58. The single-coordinate [projection](../formal/FrontierResearch/Rows/Unary.lean) and the [higher-order functional](../formal/FrontierResearch/Rows/Boundary.lean) show exactly which extensions of deletion fail. No registered search experiment was used.

The [README command](../README.md#build-the-working-paper) with Tectonic 0.17.0 and a 120-second timeout rebuilt the 59-page PDF in a fresh directory containing only the editable LaTeX and the empty output path. Both files matched byte for byte. The final build had no typesetting warnings. Checked rendered pp. 1 and 55–59, the 18 new Lean declaration links, the in-repository targets and the eight external links in the [source note](../sources/rows.md). Two draft build errors were fixed before publication. A repeated fragment broke math mode, and a prime in a nested subscript needed an uncached font. Replacing the suffix letter avoided that dependency.

| File | SHA-256 |
| --- | --- |
| [Lean exports](../formal/FrontierResearch.lean) | `64c92f012942d84d0ceef9b9e2e33f1d255aab0e51c515f65f21f1ebe003e730` |
| [Axiom inventory](../formal/audit.json) | `019a449052f16a400f9cbfb00566bcbed7b704ca3c27835cec1149601899f154` |
| [Source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3fa888a964d97bf3151cd00b9068cd540fd83d60/paper/one-test.tex) | `f92a24d4cd516661c2584b3fbf7e2738aba2cc00408a15a1df02390dd8c08ec8` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3fa888a964d97bf3151cd00b9068cd540fd83d60/output/pdf/one-test.pdf) | `b743507316a07ac1cb7d22744bdda68bfa52386ab3fe6b5e38880b4acd4681e6` |

[The issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/42) records the public revision, remote readback and CI. The theorem applies only to its specified family. No global resolution or priority is claimed.
