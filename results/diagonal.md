# Verification of exact carrier instantiation

13 December 2026 · [issue 37](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/37) · [claim](../research/claims/C031.md) · [review](../reviews/diagonal.md)

A fresh local `git clone --no-local` at [ad12361](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ad12361ed6ff9c0b0bc56bb124f53823f2d1278e) passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. The 119 exact axiom checks, kernel replay and fresh replay of the root and all imports passed. The clone stayed clean. The nine new exports use exactly propext, Classical.choice and Quot.sound.

| Formal file at ad12361 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `0ffd589c272741cd0aa4c4af97302a7128f5bf0dbee8e93e6743b8c8c3913261` |
| [Exact axiom lists](../formal/audit.json) | `24cb86404bce94373bfd6b8ab34c534d808260d6051308d17d0c8ff7caf01f49` |

- `diagonal_necessary` and `diagonal_replace` give the disjunction for the original pair and every convertible pair at the required types.
- `diagonal_recursor` forces a proper match in r when every negative binder in N is safe.
- `diagonal_carrier` forces a match in c and an unsafe negative binder if N has no proper closed subtree. `diagonal_impossible` combines the two conditions.
- `diagonal_example` tests U and Church numerals. It checks both programs' types at U for the identity body and excludes all choices satisfying the equation.
- `diagonal_iterator` exhibits the failure of unrestricted transfer for w, with a typed constructor, a required site, no proper closed subtree and a failed safety check.
- `diagonal_pattern` verifies both the successful match and a mismatch under a binder. The actual w passes at N. `diagonal_application` checks the application in context, a passing receiver and failure of the result at the substituted type.

Tectonic rendered the [45-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/f46116274f28554d3fdbe629e917dc6d91f0f924/output/pdf/one-test.pdf#page=42) without warnings. I checked pages 1 and 42–45 visually. All 199 internal PDF links and 20 added Lean references resolve. The other ten PDF targets are unchanged from the [previous check](interaction.md).

Manuscript SHA-256 `98a3242b62791b612fe35e3ae7062adc57d7e14879794aa61457dc28f06dbd8c`. PDF SHA-256 `74c5c309e4478e37df6b75d01fec0a6f49f11529c2d9cbf043a7d9bc29d92701`.
