# Checks for the receiving binder

13 December 2026 · [proof 43037cd](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/43037cd0122a561729ae7d4e3885ef615527f5b6) · [first modules 9a40c18](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9a40c181c6b61ae9f085df55ce4cca22dfe0a9c6)

A clean `git clone --no-local` of the proof passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 44 exact axiom checks, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports passed. The checkout remained clean. Each of `map_site_required`, `recursor_site_required`, `receiver_controls` and `pair_family_finite` uses exactly propext, Classical.choice and Quot.sound.

| File at 43037cd | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `087c33783da29540f95f3c3187cd191cb0bc65406cc71e2700ef955c47d66e9a` |
| [Axiom list](../formal/audit.json) | `28d18492a8fe18673c15e36146e156c651482a8258264d16247041e257087e25` |

The root file keeps the earlier 40 declarations, adding one import and four public theorems. The shared helpers now separate the required tag choices and reflection from the proof of a finite number of rows. The new family has no finite bound on the number of different test relations. The [controls](../formal/FrontierResearch/Rectangles/Examples.lean) and [local example](../formal/FrontierResearch/Rectangles/Bound.lean) test both sides of the syntactic boundary. The [next check](halving.md) includes all 44 statements and the joint paper.
