# Verification of the six-input test

On 13 December 2026, two fresh, clean clones made with `git clone --no-local` passed `./formal/check.sh` with Lean 4.33.1. The two builds ran in sequence with two threads. The checkouts stayed clean. Each run includes the exact axiom audit, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports.

| Pinned proof | Scope | Audited declarations |
| --- | --- | --- |
| [4db9e49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4db9e49c4147ffbc65a4a6374da886db6e4268d3) | One independent binder | 32 |
| [22cd2a5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22cd2a53044f65c6fb00061183f866093ec74906) | Any closed prenex argument | 33 |

The [final exports](../formal/FrontierResearch.lean) are `independent_argument`, `independent_controls`, `numeral_rows` and `strict_restriction`. The last is new in the second run. Each uses exactly propext, Classical.choice and Quot.sound. The second run rechecked the earlier declarations with the generalized carrier and policy.

| Commit | File | SHA-256 |
| --- | --- | --- |
| 4db9e49 | Root | `f61830e6b8d134d5811f308a13506b484d70fc465b63f867acbf761aabe97dd1` |
| 4db9e49 | Audit | `d42ef9254dc9aedfd7162431fc721e9e422bbc0e382b1a007adb5fa88f452fb6` |
| 22cd2a5 | Root | `53e5b72d9367f4e90573710d8512d59575231be9ee89ba984882e894e6c1e3d5` |
| 22cd2a5 | [Audit](../formal/audit.json) | `9f0d5e91555409100f5443da18a6df20523cae0bb94166bea0f50a226eed4062` |

The numeral test is an infinite family in the four-place interpretation used in C013. The strict two-binder example is a different control for the six-place interpretation. The check of the generalized theorem quantifies over every closed prenex input, without a search bound.

The [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3a499affe94a1b98fda688ead73bdc7bf1c4290c/output/pdf/one-test.pdf) was rendered with Tectonic. Poppler supplied visual and URL checks. There are ten pages with 33 link annotations. All 28 links to files on main have matching targets in the checkout. The additional pinned version and external references are unchanged from [the previous report](fibre.md). The 1999 full text remains unverified.
