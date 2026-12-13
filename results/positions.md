# Verification of the open case obstruction

13 December 2026 · [proof e3c6ee2](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e3c6ee2941eed9bdfd6a100951d48855a9390ff4) · [issue 28](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/28)

A clean `git clone --no-local` at the proof revision passed `LEAN_NUM_THREADS=2 ./formal/check.sh` using Lean 4.33.1. The exact axiom inventory for all 66 declarations, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports passed. The source checkout stayed clean.

| File at e3c6ee2 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `eae728ac4b9973ea0df06370bc2f02871800031cc4789c36e708b55301f49629` |
| [Exact axiom inventory](../formal/audit.json) | `a7ac4d6e4ec95eb639827543731035489a5ba9eb2f145339de85f82df1699442` |

- `no_body_case` uses [Body](../formal/FrontierResearch/Fibre/Body.lean) on the matrix, [endsAt](../formal/FrontierResearch/Returning/Spine.lean) at its answer binder and the [open equations](../formal/FrontierResearch/Stream/Case.lean) at a single position type. It excludes every choice of z,s,h.
- `no_church_case` instantiates this statement at the Church numeral type with no premises. Both negative theorems use exactly propext, Classical.choice and Quot.sound.
- `case_laws_separately` uses only propext. It typechecks closed Church zero, identity and two different selectors and checks the individual equations. The earlier `case_control` still verifies both laws with different input and output types.

The [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/ba675235f90904d0ba4c9383df0140943fa40142/output/pdf/one-test.pdf#page=23) rendered in 24 pages using Tectonic. Pages 1, 23 and 24 were checked visually. Poppler found 100 URL annotations, including 91 links into main. All repository targets exist. The external link set is unchanged. [Review and limits](../reviews/positions.md) · [C022](../research/claims/C022.md)
