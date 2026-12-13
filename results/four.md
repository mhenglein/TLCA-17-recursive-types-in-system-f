# Verification of the four-input test

On 13 December 2026 a clean Git clone with `--no-local` at [473aa83](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/473aa831f3436a0fd3cd17b0264cca4ecb589633) passed `./formal/check.sh` with Lean 4.33.1 and two Lean threads. The script verified all fifteen exact axiom sets, replayed the project modules and ran `lake env leanchecker --fresh FrontierResearch` including imports. The checkout remained clean.

Both new declarations `FrontierResearch.square_bound` and `FrontierResearch.square_controls` use precisely propext, Classical.choice and Quot.sound. The [inventory](../formal/audit.json) lists the sets individually. The witness needs both private tags. Lean checks each individual private choice with the default tag and checks failure when all three are available. The programs may use arbitrary impredicative instantiations.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `b1da7fdc884ad704284be9604339266f0ae1f0e7ede373cc16696d735ae421c4` |
| [Inventory](../formal/audit.json) | `3dbdd6375c2fcaf488a2043ce1b9a74c41b56d03aa1e2e706a9f82fbe017d18b` |

The paper has four main pages and two appendix pages. Tectonic rendered the source and Poppler supplied the page checks.
