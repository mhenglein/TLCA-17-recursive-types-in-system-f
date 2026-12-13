# Verification of the growing bounds

13 December 2026 · [issue 44](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/44) · [C036](../research/claims/C036.md) · [review](../reviews/growth.md)

[Proof commit 329c286](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/329c286887c63e951f4e0102e04144bbd38c35e5) passed `LEAN_NUM_THREADS=2 ./formal/check.sh` from a clean single-branch clone made with `git clone --no-local`. Lean 4.33.1 checked all 158 declarations against their exact lists, replayed the compiled modules and ran `leanchecker --fresh FrontierResearch` on the root and all imports. The clone stayed clean. Check [the issue receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/44#issuecomment-7675035661) and [inventory](../formal/audit.json). These are the additions.

| Export | Axioms |
| --- | --- |
| `growth_probe` | propext, Quot.sound |
| `growth_typing`, `growth_strict`, `growth_comparison`, `growth_common`, `growth_finite` | propext, Classical.choice, Quot.sound |
| `growth_unbounded`, `growth_exclusion`, `growth_inhabited`, `growth_quantified` | propext, Classical.choice, Quot.sound |

The [exclusion](../formal/FrontierResearch/Growth/Exclusion.lean) needs just two closed typing judgments and refutes the [raw open law](../formal/FrontierResearch/Algebra/Law.lean). It discharges the carrier shape, assignment, positivity of observations and typing conditions internally. [The controls](../formal/FrontierResearch/Growth/Control.lean) include inhabitants at the identity body for every list and a semantic function passing the full predicate yet failing every finite offset. The theorem includes (B→B)→B, which defeated [the previous method](../formal/FrontierResearch/Rows/Boundary.lean). It has no bounded search or external computation premise.

The [README command](../README.md#build-the-working-paper) used Tectonic 0.17.0 with a 120-second timeout. Only the LaTeX and empty output directory were supplied in a fresh directory. The 64-page PDF matched byte for byte with no typesetting warnings. Inspected the title page and pp. 60–64, including changes after review. Checked 25 new declaration links and 302 in-repository PDF links. The ten external PDF links were unchanged.

| File | SHA-256 |
| --- | --- |
| [Lean exports](../formal/FrontierResearch.lean) | `08653d41b9eaf9e0603566af703b09a81ebd9867ecbb9ac08b3196436ca5b49a` |
| [Axiom inventory](../formal/audit.json) | `43fd00de012a5414accaf17d25a726891d5cd94c657887cc8163aefae5c393b9` |
| [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9922be9ac05b340ff8559b8bf552e9c704a7da6e/paper/one-test.tex) | `002daebcdbe9cf76febc702b2f67f46fec560748dcf3a110c92f1724b6b4885d` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9922be9ac05b340ff8559b8bf552e9c704a7da6e/output/pdf/one-test.pdf) | `b377c2123e04c394bb76848f4bc02720c5b12d1ffc00fd40eff0d5e7597c9273` |

[Issue 44](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/44) records integration, live branch checks and the public revision. This record covers Theorem 32 only. Earlier records retain the revisions and outputs each verified. No claim of priority or full resolution.
