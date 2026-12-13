# Checks for the finite-word retractions

13 December 2026 · [issue 33](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/33) · [claim](../research/claims/C027.md) · [review](../reviews/packing.md)

From a fresh `git clone --no-local` at [d280ae3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d280ae35e711eab099a0051a223e2c823c8f0264), `LEAN_NUM_THREADS=2 ./formal/check.sh` passed with Lean 4.33.1, 89 exact declaration audits, project kernel replay and fresh replay of the root and all imports. The checkout stayed clean.

| Formal file at d280ae3 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `64e11858c888169e25452355a1c2f4a39f4a4720444ed9a11a2eb345d5b9f57c` |
| [Exact axiom lists](../formal/audit.json) | `73b039adad7242a31712f118bc2f68aa3bd9e9b841307a0de35a4a158c4d4769` |

Each of the five new exports uses exactly propext, Classical.choice and Quot.sound.

- `pack_words` proves typing and the open inverse at every natural length, for arbitrary closed R, with exact binder counts for both types.
- `pack_unbounded` fixes the target at R = I, exhibits inhabitants at both types and exceeds every proposed bound on source spine binders and leaves.
- `pack_controls` checks length ten with actual counts 11 and 5, 12 and 11, use of the source binders and absence of an isomorphism.
- `pack_reverse` excludes even a reverse embedding under the shape restriction of [C003](../research/claims/C003.md).
- `pack_boundary` checks the selection equations on all numerals and the failure on a variable at the empty answer.

Tectonic produced a [34-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/5be909141bab7eaebea0f7b9117f870cd3857b34/output/pdf/one-test.pdf#page=33) without warnings. Pages 1, 33 and 34 were inspected visually. All 140 internal URL annotations and ten new Lean references resolve in this tree. The ten external targets are unchanged from the [previous check](axes.md). The documentation revision leaves all formal inputs unchanged.

Manuscript SHA-256 `aaec521add62cc7b8e73dd64387e7e94beee75484b3261a8e46c38a8f7cd91fd`. PDF SHA-256 `7c7a25e4c7bb0a29211c700daba6b1fce88d347c3ab3a24e2a7a53a0dc219640`.
