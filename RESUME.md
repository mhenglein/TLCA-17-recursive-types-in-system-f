# Extract a recursor for a fixed observation at the actual recursive program

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-actual-step.md)

Main reference [28a19c6](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/28a19c67598989957b48ad79bc103e62b9e7dbd0) at `28a19c67598989957b48ad79bc103e62b9e7dbd0`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/99c982be825bfd85910a06ad70e61b8badb5d85b) with research through `8e934a2653870263d55910668c363c73b17072c8`.

The proposed extraction assumes both the full open law and a second equation reproducing the recursive program at a fixed observation. A finite cycle removes the supplied recursive argument under these hypotheses. The method can itself contain a separate copy of the program. All 18 controls passed with 329 contractions. The extraction proof is informal. Infrastructure passed.

## Next test

Trace the first call that produces the step head after inspecting the payload. Can cooperating translations be reduced to one such call? Check the actual open law with the Joint and Binary controls. The original question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
