# Verification of arbitrary finite word lengths

On 13 December 2026 a fresh clone made with `--no-local` at [1b17fae](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1b17faee9f80eac16999b12dfe996b4945924492) passed `./formal/check.sh`. Lean 4.33.1 with two threads built the proof, checked twenty-two exact axiom sets, replayed the project modules and completed `lake env leanchecker --fresh FrontierResearch`. The source checkout remained clean.

The [inventory](../formal/audit.json) includes `FrontierResearch.tuple_bound`, `FrontierResearch.tuple_controls` and `FrontierResearch.mendler_restrictions`. Each uses exactly propext, Classical.choice and Quot.sound. The controls include the n = 1 type equality, a repeated index, a default position, two distinct orders and witness separation for every n. No finite search or limit on the type size or word length is used.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `8a25f20e4b5bf64ff01018af74477416499b67f30160a0d323cbb311f02fb0e4` |
| [Inventory](../formal/audit.json) | `fef3a234b434fb65b99a3fe9c241368e7ce646ec08f72954482367e237b1c224` |

Tectonic built four main pages and four appendix pages. Poppler rendered the revised pages for inspection. The repository reproduction script is a separate infrastructure test.
