# Verification of the finite observation argument

The [proof at d8c758b](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d8c758b39e2bbe5deb64c6be7a20ab0e507474cc) passed `./formal/check.sh` on 13 December 2026 in a fresh, clean Git clone made with `--no-local`. The checkout stayed clean. Lean 4.33.1 with two threads built the library, audited twenty-nine declarations, replayed the project modules and passed `lake env leanchecker --fresh FrontierResearch` with imports.

The new [public theorems](../formal/FrontierResearch.lean) are `finite_body`, `finite_answer` and `finite_controls`. The [inventory](../formal/audit.json) and actual audit give exactly propext, Classical.choice and Quot.sound for each one.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `c1f533d4accc842123297b8e16dc5a201213d2e6e21e0b24d7d436af89730d1e` |
| [Inventory](../formal/audit.json) | `366dc53bdaa2c6dea65760755582b13f4efcc5b7828f8c75aa1fa70334fe005d` |

The controls exclude the two higher-order carriers with inner A → A and (A → A) → A. The second is false under every assignment and fails the earlier syntactic condition. The existing identity and reverse embeddings remain in the audit. No bounded search was used.

Tectonic rendered eight pages. Poppler rendered the pages for inspection and reported 26 links. All 21 main-branch file destinations exist in the tree. The linked nine-page predecessor was verified at the pinned GitHub revision. Its SHA-256 is `bc064623e6bc98ad57008de17cb477c121296122bc8740b72e525addf76f3eec`. External source limits in [the previous report](truth.md) still apply, including lack of direct access to the full 1999 text. The [reviews](../reviews/fibre.md) are independent of the build.
