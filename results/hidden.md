# Checking the hidden child test

13 December 2026 · [issue 35](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/35) · [claim](../research/claims/C029.md) · [review](../reviews/hidden.md)

From a fresh source-only `git clone --no-local` at [1726d10](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1726d10cb6ccb60b0f28dd03fb6338c878ee58ea), `LEAN_NUM_THREADS=2 ./formal/check.sh` passed with Lean 4.33.1, all 102 exact declaration audits, project kernel replay and fresh replay of the root and imports. The checkout stayed clean. Documentation has no effect on the formal inputs.

| Formal file at 1726d10 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `48794374d3d79bb922a4b6e15dce14e06b0a9acc6d3cbef7d9ece18eb422da0b` |
| [Exact axiom lists](../formal/audit.json) | `09d566ccc4a09a7bc996d2bf3abf764ed9354b6e40dad554284c6190f71cd714` |

The new exports use exactly propext, Classical.choice and Quot.sound, except `hidden_raw` which uses only propext and Quot.sound.

- `hidden_iterator` checks the ordinary iteration programs, both open endpoint types and the conversion.
- `hidden_predecessor` excludes recovery from C (j[M] u). The inner relation varies with the two steps.
- `hidden_decoder` applies the additional projection hypothesis. It excludes every decoder for the usual constructor, and every constructor with a decoder and the specified iteration law.
- `hidden_raw` checks the raw inverse, attempted recursion rule and failed identity judgment. The last two concern the attempted recursive program.
- `hidden_injects` checks injectivity and nonempty output at bottom in the raw model.
- `hidden_shapes` verifies the Scott and P instances, including inhabitation for G and the conflict with the computation of [C025](../research/claims/C025.md).
- `hidden_controls` gives a typed decoder at every constant shape. At identity it checks failure of the usual constructor and success with a different one.

Tectonic rendered [38 pages](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/37d3a116f54137d05030cf1a623b0b7676435642/output/pdf/one-test.pdf#page=37) without warnings. Pages 1, 37 and 38 were inspected visually. The 163 internal PDF link annotations and nine new Lean references resolve in the tree. The ten other targets are unchanged from the [prior check](tower.md).

Manuscript SHA-256 `f0076ff08880352c88a74776542250c59f4368cf9d00bf521c9927686d253580`. PDF SHA-256 `28a21072472b1847f6d557d698df058d687aaa5ef49c978bd6cdfbf74461291d`.
