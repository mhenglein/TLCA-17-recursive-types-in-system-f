# Verification of the two-stage test

The [proof tree at 1d49b30](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1d49b3084a13e4816c31152e02fd152bb6ff197d) was cloned with Git's --no-local option on 13 December 2026. The checkout was clean before and after `./formal/check.sh`. Lean 4.33.1 checked the build, all thirteen exact axiom sets, kernel replay of project modules and fresh replay including imports. All passed.

The two new declarations are `FrontierResearch.callback_bound` and `FrontierResearch.callback_controls`. Both report only propext, Classical.choice and Quot.sound. The [inventory](../formal/audit.json) covers the preceding eleven declarations too. No bounded exploration is used.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `1e00448858748ed42c07c27eb35bf35867805ef6ff690f62411cc2d1f2895b24` |
| [Inventory](../formal/audit.json) | `d05bd0286741a8d960cf42e294e9bac2bb926f67519356e953475cd9cfaed4be` |

The paper now has four main pages and a one-page appendix. Tectonic generated it without overflow warnings. The revised opening, transition and appendix were inspected in the Poppler rendering.
