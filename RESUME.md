# Review a proposed obstruction for all finite System F carriers

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Source](notes/global-column-cuts.md)

Main reference [d36aa20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d36aa20aecb2d43cc29f3eaea82d7e00089cc8bb) at `d36aa20aecb2d43cc29f3eaea82d7e00089cc8bb`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/16acc17336dcda93754b310744bec78c62bbb45d) with research through `27d94ca316f48f382d9d02f1b758358f27572c7d`.

Candidate negative answer under the stated open βη interpretation and the source rule allowing two arrow-domain steps. The argument would preclude Z(S) ≤ S for Z(X) = ∀A.(X→A)→A at every finite S. It corrects the earlier individual transfer assertion in the attachments note. The transfer and two column probes passed 13, 16 and 16 checks. The cut probe examined 10,180 closed types. The forest, word and shift lemmas passed isolated Lean 4.33.1 stdin checks. Infrastructure and E001–E004 passed. The fully expanded unused copies at three Z layers were inconclusive in the original test. Neither the probes nor the Lean lemmas certify the general argument. The separate reconstruction remains outstanding.

## Next test

Audit the two conservation tests, especially the local typings after replacing consumed public bindings and matching private substitutions. Compare with the independent reconstruction on issue 117. Check that the source positivity convention and open law are sufficient. Keep the original status open pending independent verification.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
