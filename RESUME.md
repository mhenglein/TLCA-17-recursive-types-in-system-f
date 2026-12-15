# Keep the same terminal answer when a label is omitted

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-omission.md)

Main reference [c7fd7f8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c7fd7f83100da1272b11874043510e0f47603f3c) at `c7fd7f83100da1272b11874043510e0f47603f3c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8ff04a0e813338017292a73119ac096d08e82ab5) with research through `b0bc7630ee971a39e3f8285c98c38f3f6f36e26b`.

The sketch uses the full open equation at H to force an exact answer for one payload that passes every proper restriction of the leading labels. Both probe groups passed, with 19 and 42 checks, and infrastructure passed. Focused Lean tests of the endpoint and handler do not establish the general argument.

## Next test

Vary the predicate at one fixed label while keeping the outer record fixed. Test whether a missing reply must change the same argument. The unrestricted System F question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
