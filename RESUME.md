# Unfold private type arguments for a bounded replay

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Research note](notes/global-unfolding.md)

Main reference [c0528d5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c0528d54cdfe4ccf6264b2d40a42c41dff63802a) at `c0528d54cdfe4ccf6264b2d40a42c41dff63802a`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/267f619a672f689ce7f4d074f2ad3048ef20c65c) with research tracked through `f778b7e5cb1d0c781e1d416567658fdb31c64db6`.

The sketches track type dependence and use finite unfolding to replay a bounded handler computation. Mixed variance can return information at the leaves. The spine, dependence, continuation, CPS and unfolding probes passed, including 23 unfolding checks. These controls do not establish a general retraction. The infrastructure checks passed.

[Localize dependence on a fresh variable](notes/global-relative.md) · The new sketch localizes the dependence test to choices involving a fresh variable. The relative probe passed.

## Next test

Examine the actual production of returned private values inside the callback with the payload still free.

Test which fresh input dependencies remain essential with an unspecialized continuation and earlier private type choices.

Follow the Global Attack Board on main. Earlier formal work remains archived. Keep new formalization and typesetting on hold.
