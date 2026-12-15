# Track the first dependent binder of a positive domain

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-residual.md)

Main reference [f523ee1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f523ee197a6ce0f38ce427943d26f3b18d1bc9ab) at `f523ee197a6ce0f38ce427943d26f3b18d1bc9ab`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/41b03e13705b10f27194d53c02f78dd87c94ab08) with research through `aaa7f2a7e2ba0abf7f1641ad3e786502104dbc92`.

For the split Z(S) ≤ T on closed types, the sketch recovers S through an instance of a non-atomic positive proper domain of T, with the permitted auxiliary b of type ∀A.A. The five probes passed, including fourteen checks of the domain calculation. Infrastructure passed. The instance can still hold a large family of records.

## Next test

Test whether a fresh result type prevents recovery at nested existential types. The general representation question is open.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
