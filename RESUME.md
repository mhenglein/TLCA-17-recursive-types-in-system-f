# Observe the full step after a fixed prefix of closed children

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-typed-lists.md)

Main reference [a02aa9f](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a02aa9ff74cb1518adb248190344280510a0be44) at `a02aa9ff74cb1518adb248190344280510a0be44`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/001b53862964349d58f24e0e34f14567efa72282) with research through `1ff5857407c306fbb8c22d21fc1b7026d0c951ac`.

For D(X) = N → Option(X), a proposed full solution would yield a single typed application list observing the step after a fixed prefix. Neither the prefix nor the list depends on the payload. This conditional argument is informal. The deletion controls covered 2,744 policy tables and 4,651 chains. All 11 typed comparisons and infrastructure passed.

## Next test

Test whether the recursive function must itself act by an application list on a free variable. Equality only at constructor outputs is insufficient. The original question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
