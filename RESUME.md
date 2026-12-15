# Trace whole type arguments across repeated passes

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-layer-origins.md)

Main reference [2a8c5d0](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2a8c5d0803affb39786077b64191a55bb09e6fa7) at `2a8c5d0803affb39786077b64191a55bb09e6fa7`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9a972ec70b687f491c7ad973b3ad58d51cb2ffbf) with research through `d87f60bd89595a68d5b743751e484569d0f68a11`.

The draft requires every whole type argument originating in a deeper copy to occur one copy earlier after shifting the recorded origins. An example passes the ordered visit test and fails this stronger condition. The three probe groups passed, including 52 open checks on origins, and the infrastructure gate passed. The System F question remains open.

## Next test

Test whether repeated visits to the same binding position can discharge all the parent conditions for transfers of both signs. Keep the terminal open identity in the test.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
