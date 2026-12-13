# Verification of the continuation proof

13 December 2026 · [issue 30](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/30) · [proof b6b89f0](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b6b89f08d9142315bcbecef4672f33d05838151e)

From a fresh `git clone --no-local` of the proof revision, `LEAN_NUM_THREADS=2 ./formal/check.sh` passed on Lean 4.33.1. All 73 exact audit lists matched. The project kernel replay passed and `lake env leanchecker --fresh FrontierResearch` passed on the whole import tree. The checkout stayed clean.

| Formal file at b6b89f0 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `c61ced1330495264f1756708ed4484791860c7e8a20c0e0c804399514420179d` |
| [Axiom inventory](../formal/audit.json) | `62a1677948e9414156b388c2a1fb22f4782ee65c16bc832bc0a99deda52b043d` |

All three exports use exactly propext, Classical.choice and Quot.sound.

- `no_continuation_case` takes the syntax proof for the simple matrix and the bound on its type variables. The [case predicate](../formal/FrontierResearch/Stream/Case.lean) supplies all remaining assumptions.
- `wrapped_church_control` checks a closed term at the example, both syntax exclusions and the theorem there.
- `infinite_continuation_tests` checks the failure of the global finite count for both full tests in this example. It reuses the [raw numeral shift](../formal/FrontierResearch/Six/Infinite.lean) and checks membership in the present binary relations separately.

Tectonic rendered the [29-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/dcd16bb37f12fad360ec468574bec9f0baaec5c7/output/pdf/one-test.pdf#page=27) without warnings. Pages 1 and 27-29 were inspected visually. The PDF has 122 URL annotations. All 113 internal paths resolve in this tree and all 12 new declaration references point to named theorems. The remaining nine targets match the [previous external link check](markers.md) exactly. The integration edits do not change any formal input.

Manuscript SHA-256 `a6df4e4eb69f900defb58b5a69bfbf393edb032250b0767ee212ca4f51c619ab`. PDF SHA-256 `9d6b79292a32c2899e38650bc0b77458c20e599eedce657cbdf2917362bf7a9a`.

[Claim](../research/claims/C024.md) · [Review](../reviews/continuation.md) · [Research notes](../notes/continuation.md)
