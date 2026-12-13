# Verification of the bound answer

On 13 December 2026 the [proof at 4c54d46](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4c54d4601ba2dab619b6cc8abc03f0453b3f4224) passed `./formal/check.sh` in a clean Git clone made with `--no-local`. Lean 4.33.1 checked all seventeen exact axiom sets, replayed the project modules and completed `lake env leanchecker --fresh FrontierResearch` with imports. Git reported no changes before or after the run. The script used two Lean threads.

The new declarations `FrontierResearch.bound_callback` and `FrontierResearch.bound_controls` each use exactly propext, Classical.choice and Quot.sound. [All earlier checks](../formal/audit.json) ran too. In particular C006 now uses the policy allowing all candidates at each available tag. The original theorem on programs has no additional hypothesis. The new control uses identical tags in the two tests and changes only the permitted relation at tag 3.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `c5498d99b396e3ee24a1aba1d5a6b9d6c72541ee5e6c235161349dfa91731bd0` |
| [Inventory](../formal/audit.json) | `161e087f7bb257f71c1c699d51ebcdd45140685d654b35f64c230c0b02422154` |

Tectonic generated four main pages and three appendix pages. Poppler rendered the updated opening and Section 7 for visual inspection.
