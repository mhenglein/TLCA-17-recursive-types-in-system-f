# Checks for the isomorphism argument

13 December 2026 · [issue 32](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/32) · [claim](../research/claims/C026.md) · [review](../reviews/axes.md)

From a fresh `git clone --no-local` at [c099e61](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c099e61f9358d3705e006999ad6799b360121482), `LEAN_NUM_THREADS=2 ./formal/check.sh` passed with Lean 4.33.1, 84 exact declaration audits, project kernel replay and fresh replay of the root and all imports. The clone stayed clean.

| Formal file at c099e61 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `668ce42997a58e11d1073ac0495fb9275ea94852720aa25d2c14d2a28dc4bab5` |
| [Exact axiom lists](../formal/audit.json) | `461b3908e39cfca0b9b0d255d5690b099351dce432564043dae1affa53af8542` |

Each of the five new exports uses exactly propext, Classical.choice and Quot.sound.

- `iso_position` checks both directions of the test at arbitrary types. `iso_spine` proves the equality of the two counts from the two actual equations.
- `iso_obstruction` rules out all pairs for the stated isomorphism and checks the local logical equivalence, without assuming either side.
- `iso_escape` is a necessary condition on the one-sided encoder. `iso_controls` includes the strict decrease, the exchange isomorphism and the test on unused binders, term positions, an input containing quantifiers and a position beyond the end.

Tectonic produced a [32-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/5df77e5d7cb3372511bd073483ff0fee06555c79/output/pdf/one-test.pdf#page=31) without warnings. Pages 1, 31 and 32 were inspected visually. All 129 internal URL annotations and nine new Lean references resolve in this tree. All ten external targets are unchanged from the [last check](scott.md). The documentation revision leaves the formal inputs unchanged.

Manuscript SHA-256 `ff88aa96911a746f23dce3305d90cdb4818df90346495de36d1f44f6a9705be9`. PDF SHA-256 `2fb475530f0ca2a51b175bbf40dd0cba97a218848ac29918ae72acedb192ffce`.
