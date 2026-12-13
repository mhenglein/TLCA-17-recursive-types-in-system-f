# Verification of the child packages

13 December 2026 · [issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) · [C040](../research/claims/C040.md) · [review](../reviews/packages.md) · [E001](../experiments/records/E001.md)

[Independent branch record](positive_encoding/README.md) covers the scoped checks before integration. [Combined verification](components.md) pins the proof commit, [kernel replay](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47#issuecomment-7677480622), paper build and hashes. There are seven public additions for this attempt in the [central file](../formal/FrontierResearch.lean).

| Export | Checked scope |
| --- | --- |
| `packages_live_typed`, `packages_relay_typed` | Both constructors have type N→N given the closed typing premises. The latter typing works for every closed reader type. |
| `packages_separate`, `packages_live` | Each stated program fails even Next. |
| `packages_case` | The direct live program cannot satisfy both laws. |
| `packages_single` | Every successor satisfying **both** laws at N passes the single-handler restriction. |
| `packages_relay` | The general builder with the stated reader grammar and original call cannot satisfy both laws. |

The exact axiom set for each is `propext`, `Classical.choice`, `Quot.sound`. No experimental result enters Lean. The negative conclusions do not include all successors at N.

## Program checks

From the root with Python 3.12.5, run `python3.12 scripts/check.py --experiments`. The [manifest](../experiments/manifest.json) gives E001 a 60-second timeout. There is no seed or external input.

| Script | SHA-256 |
| --- | --- |
| [Worker revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/f432a405adcc849b994c929bf87784d0dcf897ce/experiments/positive_encoding/check.py) | `9e224f93384cbce59c9054e243d9bd5de57dedc8053f3f543f715cdda88a3b4e` |
| [Registered revision](../experiments/positive_encoding/check.py) | `75ede02a4444ce93666e8e1f474ec50776f5f148cecd076f232c8ded5372ae79` |

I compared all 43 individual output lines with the original. They were unchanged. The registered script counts the checks and gives one final JSON verdict. The expected cases passed in 615 cached contractions with a 20,000 limit. A scratch copy with limit zero reported UNKNOWN. A second copy requiring 44 checks reported FAIL. Neither mutation is in the repository.

These calculations include a changed-handler example between different positions and a failed same-type fold on an open variable. The exact cancellation argument on [p. 80](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/output/pdf/one-test.pdf#page=80) is an ordinary proof. The [issue record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) tracks integration and the public checks.
