# Verification of the closed-component tests

13 December 2026 · [issue 46](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/46) · [C039](../research/claims/C039.md) · [review](../reviews/components.md) · [reader checks](packages.md)

The integration branch started at [5782edf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/5782edf3641cb46838b91ddbb5c8b2648a416f23). It merged the [released subtree proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f6be50f528a5b9f2dbca6a3c20917d79e93e01e0) by ancestry in [61f0384](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/61f0384b4e51e577f0243f613082c5a586d2acb5) and [the separate package proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b6dc2e125a547758e3f9fd85111c8e32d5ca61f7) in [c9c258f](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c9c258f986254dc0fa133bdf2ab748e63e930271). I compared the module contents with each branch and added the [combined exports and audit at c965e09](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c965e09f50824a1292737d49a273628deb3bea5a).

## Formal check

I ran `LEAN_NUM_THREADS=1 ./formal/check.sh` on [c965e09](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c965e09f50824a1292737d49a273628deb3bea5a) from a separate `git clone --no-local --single-branch`. Lean 4.33.1 built the project. All 190 declarations matched the exact axiom sets. Both the root kernel check and `lake env leanchecker --fresh FrontierResearch` passed. The latter replays the entire import graph. The clone stayed clean. See the [replay receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/46#issuecomment-7677479600). The [seven reader results](packages.md) share this replay. The thirteen additions below concern subtrees.

| Export | Exact axioms |
| --- | --- |
| `components_selector`, `components_inhabited`, `components_collision` | propext, Quot.sound |
| `components_positive`, `components_empty`, `components_identity`, `components_exact` | propext, Classical.choice, Quot.sound |
| `components_recognition`, `components_interval`, `components_fixed` | propext, Classical.choice, Quot.sound |
| `components_example`, `components_mixed`, `components_repair` | propext, Classical.choice, Quot.sound |

[Examples](../formal/FrontierResearch/ProperSubtree/Example.lean) and [controls](../formal/FrontierResearch/ProperSubtree/Control.lean) type both programs separately at X and P(X) for both examples. The mixed one cannot pass the all-positive test. Type substitution invalidates a test with only O→O marked. Adding its component O separates the two substitutions. The repaired assignment at I→I passes the previously failed site. [The selector failure](../formal/FrontierResearch/ProperSubtree/Selector.lean) concerns the arbitrary-union step alone.

## Working paper

I used the [README command](../README.md#build-the-working-paper) with Tectonic 0.17.0 and a 120-second timeout in a fresh directory containing only the LaTeX source and empty output directory. The 80-page PDF matched byte for byte with no warnings. I inspected page 1 and pp. 70–80. Each of the 57 added Lean links names a declaration. The PDF has 388 repository link annotations. The ten earlier external annotations remain. One new citation, Pitts, spans two lines and produces two more annotations.

| File | SHA-256 |
| --- | --- |
| [Lean exports](../formal/FrontierResearch.lean) | `9c509e3581344da6b0a46eac76fd14e4ec570c6d10ed3c8144129348c941237b` |
| [Axiom inventory](../formal/audit.json) | `da0b14a3f14d81f86e6efe7e8ff33f2959d0513d0a0b4bd27ca065e94f32e4d4` |
| [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/paper/one-test.tex) | `2f3480688895ce8de253f5af251eb5e96dbf3c67da9506ef291b178a9b298bdb` |
| [PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/output/pdf/one-test.pdf) | `f0455fc473872224d49a2fc709d14be60b19e98cc759e8c04cf0b34b2b439985` |

The [issue record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/46) tracks public verification and the exact integration revision. The result uses all hypotheses of C039 and does not decide TLCA 17.
