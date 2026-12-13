# Verification of the tests at distinct types

13 December 2026 · [issue 38](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/38) · [claim](../research/claims/C032.md) · [review](../reviews/probes.md)

A fresh `git clone --no-local` of [d07d750](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d07d7508367b4de1f7065e97fd7a583787afe0e7) passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 126 exact declaration audits, kernel replay and fresh replay of the root and all imports passed. The clone stayed clean. The seven new exports each use exactly propext, Classical.choice and Quot.sound.

| Formal file at d07d750 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `78422b8c2447123accee3430fd80b2c345bbc7ec49cd86a688386cc39c58f539` |
| [Exact axiom lists](../formal/audit.json) | `73c344c4407aaa567c5eef02d3bad0054a44c3453ff6ee4457e1328a2a6054af` |

- `probes_constructor` checks every constructor at the indicated carrier class, with an arbitrary value in the first disjunct of the test. The application in the paper uses c bottom there.
- `probes_recursor` forces a proper match in r. `probes_exclusion` rules out all pairs when there is no proper closed subtree.
- `probes_iterators` specializes to the two iterator types for any body. `probes_two` checks both program types at the first, failure of the previous single test and success of the new two tests for the same constructor.
- `probes_mixed` checks the shape and propositional value of the mixed carrier, both program types and failure of the large test for every finite list of closed types different from the carrier.
- `probes_no_transfer` checks distinctness, every smaller test and failed transfer for the same typed constructor at every positive length. The length is a universal natural variable. No bounded search.

Tectonic rendered the [48-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/79e3019b6e2ef21da3011fed1d7e4c519bee35a4/output/pdf/one-test.pdf#page=46) without warnings. I checked pages 1 and 46–48 visually. All 216 internal PDF links and 17 new Lean references resolve. The ten external PDF targets are unchanged from the [previous check](diagonal.md).

Manuscript SHA-256 `1bb442e7e1ce19e654b3d3e29632916ab66c4b0801ad19d44f89e41bd7c99c5b`. PDF SHA-256 `95d1fb8318397766a16869b5cc0bedc5a5455c94b2fc683c8c044ecba220a80c`.
