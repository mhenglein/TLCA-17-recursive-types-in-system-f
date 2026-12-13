# Checks of the direct recursor test

13 December 2026. [Proof commit 60de1bf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/60de1bf3b747f60950c73fc8e91652b4cc00dd6c) incorporates [04b15fd](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/04b15fda08e61813cfed12105147897b5b6c3a4b). The [earlier evidence](instances.md) distinguishes the ordinary shared-table control from the finite relations theorem.

A new clean `git clone --no-local` of the proof passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. The 40 exact axiom checks, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports all passed. The checkout remained clean. Each of `map_instance_required`, `recursor_instance_required`, `recursor_instance_control` and `open_rule_typed` uses exactly propext, Classical.choice and Quot.sound.

| File at 60de1bf | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `3158b65e7b5a71532fc1083a7b234871a1c692acf3f308532121096726f97bd4` |
| [Axiom list](../formal/audit.json) | `33566830e135a82944604d295842d7c70d437f67cdb7cf8c2893842263e43ea3` |

Tectonic rendered [the paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/e102766904252be2d88367e1801202193846c2f1/output/pdf/one-test.pdf) with 13 pages. Pages 1, 11, 12 and 13 were inspected. Poppler found 49 link annotations. All 44 links into the main tree resolved to files in the checkout. The five external and historical targets are unchanged from [the previous report](instances.md). The exact clauses of the 1999 interpretation remain unchecked. The proof uses [Geuvers, Definition 5.3](../sources/geuvers.md).
