# Test the depths of two uses of one binder

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-phases.md)

Main reference [12a416e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/12a416e9d09dca2c138273e6c4c0ad1b40f18648) at `12a416e9d09dca2c138273e6c4c0ad1b40f18648`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3f51d85975d59494f89ac526d4ea1284b89e9a82) with research through `a9a2d5cd393ba0b088c56d131ac4e8647394947e`.

The sketch forces a binder with one use at an even arrow-input depth of at least two and another at an odd depth of at least three for the full Z or H law. The five groups of probes passed. Of 173,442 closed types through twelve nodes, 166,389 meet the proposed exclusion condition. The infrastructure gate passed. These tests leave carriers with deeper mixed occurrences open.

## Next test

Check whether a constructor inside a second call can use a declaration stored elsewhere in the carrier. The original System F problem remains open.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
