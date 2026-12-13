# Verification of the multiple-binder case proof

13 December 2026 · [proof 2eb3ab6](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2eb3ab62c3c3ced5af35be56dee9fe7d57915b42) · [issue 29](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/29)

A clean `git clone --no-local` at the proof revision passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 70 audited declarations matched their exact axiom lists. Project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports passed. The checkout remained clean. Each of the four new exports uses exactly propext, Classical.choice and Quot.sound.

| File at 2eb3ab6 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `e5c7cc5528eb052e90fe76214f5a42f55075cf8c3877b37960a17ec05dafb3aa` |
| [Exact axiom inventory](../formal/audit.json) | `50545aa8e77e94c4fe33025cd64184a5e137f9e11de06339f40f04c66f240f8b` |

- `no_spine_case` assumes the [specified domain grammar and sign condition](../formal/FrontierResearch/Markers/Shape.lean). `no_prenex_case` specializes to every closed prenex position type, with no sign assumptions or limits on the three programs.
- `interleaved_case_control` checks a closed inhabitant beyond the earlier matrix grammar, a successful application of the new exclusion there and an input outside the new grammar. `marker_control` includes a vacuous binder, both orders of the tags and two missing-marker tests.
- [C022](../research/claims/C022.md) was rechecked, including both controls, after the [typing lemma](../formal/FrontierResearch/Positions/Relation.lean) was generalized. Its public statements and axiom lists did not change. Its proofs still use identical tags on both sides.

Tectonic produced the 26-page [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b1f5b4452d120758e1200396f66f7636f162e03f/output/pdf/one-test.pdf#page=25). Pages 1, 2, 19, 22, 25 and 26 were checked visually. Poppler reported 110 URL annotations including 101 links into main. All repository targets exist. All 10 Lean references in §§25-26 resolve to declarations. The ACM page returned 403, and the older Munich address failed DNS. The title links now use the [pinned 1999 copy](../sources/icfp99.md) and the [Chalmers copy, §3.6, Lemma 1](https://www.cse.chalmers.se/~abela/tcs04.pdf#page=27), SHA-256 `df72907eebb556174dcea8c4e7cdc03573076710e16454c75ea973deabac5c73`. The two pinned GitHub targets were verified by file metadata. The seven remaining destinations returned HTTP 200, including the Chalmers replacement.

Manuscript SHA-256 `98d6e6291e00c79df2855ad8fec983f6532bedd2f50b8f69f283644ac5531a4d`. Rendered PDF SHA-256 `a21d8c1eaca1ae0f0618a6d3b0ef36fbd1b691e9daa7614e4fd30985de4191ec`. The integrated source note and documentation change no formal inputs. [Review](../reviews/markers.md) · [C023](../research/claims/C023.md)
