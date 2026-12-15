# Separate repeated fresh calls from recovery of the open input

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-recurrence.md)

Main reference [d5f9ea7](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d5f9ea7d94d8df5bc5865d89435b6a0b7304655a) at `d5f9ea7d94d8df5bc5865d89435b6a0b7304655a`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8c0dbc737dc37714aa8193620d286588b0ceb68e) with research through `2f1db470effcf56e9927d48d2bbbb824c1608fb0`.

One fixed coalgebra pair passes every successive fresh-head test in the sketch. The remaining map at depth n is the n-fold iterate of a map that identifies distinct closed packages. Thus the fresh heads alone cannot force a contradiction. All four probe groups passed, including 54 recurrence checks. The infrastructure gate passed.

## Next test

Trace a bare type variable through both copies of the identity computation. Test whether a hidden choice can bypass the final return. The original open System F equation remains unresolved.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
