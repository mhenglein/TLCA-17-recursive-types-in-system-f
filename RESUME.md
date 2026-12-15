# Unfold private type arguments for a bounded replay

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Research note](notes/global-unfolding.md)

Main reference [c0528d5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c0528d54cdfe4ccf6264b2d40a42c41dff63802a) at `c0528d54cdfe4ccf6264b2d40a42c41dff63802a`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/267f619a672f689ce7f4d074f2ad3048ef20c65c) with research tracked through `512081d5ad53e004d1fb3cb3dd1389cf47cfc1aa`.

The sketches track type dependence and use finite unfolding to replay a bounded handler computation. Mixed variance can return information at the leaves. The spine, dependence, continuation, CPS and unfolding probes passed, including 23 unfolding checks. These controls do not establish a general retraction. The infrastructure checks passed.

## Next test

Test which fresh input dependencies remain essential with an unspecialized continuation and earlier private type choices.

Follow the Global Attack Board on main. Earlier formal work remains archived. Keep new formalization and typesetting on hold.
