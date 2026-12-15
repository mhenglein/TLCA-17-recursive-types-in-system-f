# Trace a producing call and distinguish a hidden code from a recursive child

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-step-scope.md)

Main reference [fe58fdf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/fe58fdf74b9badf4a428223c80786d872b96bf65) at `fe58fdf74b9badf4a428223c80786d872b96bf65`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/daca5418d75502123c580a7c49bc6131598d7b3d) with research through `a299a6dc28e319af64f29974217c91325d3eb4ab`.

In the finite method presentation the draft isolates one call producing the step head, even after payload inspection. For the selected positive body a hypothetical split lets a companion function recover the payload from a code. Such a code need not represent a recursive child. The split remains unproved. Infrastructure and both controls passed with 28 and 49 checks. The general arguments remain informal.

## Next test

Track the reading function and the code together across repeated visits. Test whether the same assignment must persist and whether an abstract pattern can meet those constraints. The original question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
