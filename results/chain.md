# Verification of the composition example

On 13 December 2026 a fresh clone made with `--no-local` at [fd43d5e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/fd43d5eea0ac7b8e1037acef3607f0f7c243da51) passed `./formal/check.sh`. Lean 4.33.1 with two threads built the proof, checked all twenty-three axiom sets against [the inventory](../formal/audit.json), replayed project modules and completed `lake env leanchecker --fresh FrontierResearch` including imports. The checkout was clean before and after. The exact set for `FrontierResearch.composition_obstruction` is propext, Classical.choice and Quot.sound.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `4e0d06145ae6bc477ba3f3b3be98b747c8c26e8380a67278a4be5cceee5dace7` |
| [Inventory](../formal/audit.json) | `547b596ba69d27b61eaa7f152ddeea08591dcad4745a2b666a517c21b7eb7237` |

The result quantifies over all finite lists. An empty list has no required tag, and repeated nonzero entries still force the same index. There is no search bound. The independently checked profile result concerns a distinct family.
