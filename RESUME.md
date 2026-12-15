# Check local typing and residual replacement in the cut proof

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-local-views.md)

Main reference [fe609c5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/fe609c58c43fab3e7d188850481cc97a17f09ae5) at `fe609c58c43fab3e7d188850481cc97a17f09ae5`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd) with research through `ac19420cbc1531396cd96daa9c76f8a3d83e67a7`.

The [cut proof](notes/global-column-cuts.md) and [independent reconstruction on main](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/fe609c58c43fab3e7d188850481cc97a17f09ae5/notes/global-frontier-review.md) agree on the negative answer under the open βη interpretation. The local verification supplies two further focused Lean checks. All six Lean blocks across the two notes ran via stdin, including a readback of the existing H result. The local views and two column probes passed 6, 16 and 16 checks. Infrastructure passed. The general proof is ordinary mathematics and requires wider review. The frozen pre-reset material on this branch is separate from the current proof.

## Next test

Audit the extraction of a chronological run and a typed residual visit with the same addresses from arbitrary programs. Keep the distinction between source positivity and strict positivity. The reader alone remains open. The exact probes stay here with their dependencies. See main for the current review status.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
