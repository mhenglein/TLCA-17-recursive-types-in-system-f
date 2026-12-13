# Verification of the stronger bound

The proof at [d11093d](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d11093d8bd70e275ff9f542db21927ef55b23ec4) passed `./formal/check.sh` on 13 December 2026. A fresh Git clone with `--no-local` was clean before and after the run. Lean 4.33.1 with two threads built the project, verified the nineteen exact axiom sets, replayed the project modules and completed fresh kernel replay including imports. [Merging the preceding review](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a1b43fc136fcacd5331c565b7bd3d4c6256bbbe8) left the Lean source and audit files unchanged.

Both `FrontierResearch.returning_bound` and `FrontierResearch.returning_controls` use precisely propext, Classical.choice and Quot.sound. The [inventory](../formal/audit.json) lists all nineteen checks. The controls distinguish a reference to the outer variable from a reference to the nearest one. They verify that the new class contains the closed identity callback, that its count is zero, that applying P increases it to one and that the carrier from C007 lies outside the class.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `cfecca4fd83c1be8ff719b2a17466896f6ea5d32f2f52f9711b3bd73accb703d` |
| [Inventory](../formal/audit.json) | `82b5793972976677f3a0c56a35c18488d1a0ad80e4d8d719890eeed4e3a274f0` |

Tectonic generated four main pages and three appendix pages. Poppler supplied the page inspection. The repository reproduction script checks the project infrastructure separately from the Lean command.
