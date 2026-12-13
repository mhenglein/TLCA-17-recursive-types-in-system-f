# Verification of the two-input selector

13 December 2026 · [issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) · [C041](../research/claims/C041.md)

The [branch record](selector-unions/verification.md) identifies the five proof files, local controls and checks through [c8d586a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c8d586a384c058d3367e0e6d8bac7f5f6928dec9). The [ordinary argument](../notes/selector-unions.md) records the branch before root integration. The integrator compared the five files with their submitted revision and verified their hashes, then imported SelectorUnions.Control into the root. The new entries in the [public audit](../formal/audit.json) are as follows.

| Public declarations | Exact Lean axioms |
| --- | --- |
| `selector_signs` | propext |
| `selector_recovery`, `selector_inhabited` | propext, Quot.sound |
| `selector_fixed`, `selector_both`, `selector_unions`, `selector_exclusion`, `selector_example`, `selector_guarded` | propext, Classical.choice, Quot.sound |

The [clean combined check](article.md) at [0c07e4f](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0c07e4f3ae0eb7d0a75dca3ca1e3aedead8d4fa6) passed with all 206 audits and fresh replay. The [reviews](../reviews/selector.md) check why equality on closed arguments suffices for the predicate equation on raw values. Neither the construction nor its audit proves an unrestricted fixed point result.
