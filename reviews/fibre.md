# Two independent readings of the finite observation proof

13 December 2026 · [issue 15](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/15)

## Paper first

A fresh reader started with Problem 17, read the paper, checked Geuvers Definition 5.3 and the proposed obstruction of Régnier and Urzyczyn. The reader did not consult Lean or repository notes. The draft TeX had SHA-256 `a05490897b40d137b003be2a257bdd117b5a7a1c8edbfb130270d6a08844fa8e`.

The reader reconstructed the finite list of row tests, the two policies, the masks, promotion of codes and the contradiction from a self-related sequence. The reader found no fatal counterexample but asked for several points to be made explicit.

- State pure System F and freshness at P. State that the extra bit test retains the total choice.
- Prove why a total result makes the baseline pass. Separate the body and quantified cases because their baseline assignments differ.
- Identify masks as model operations. Use the baseline test on the codes before applying the decoder to the codes themselves.

The revised introduction and Sections 6 and 7 address these requests. In the last step rows i and j with i less than j differ on input j. No symmetry of the relation is used. The revision is the integrator's resolution. The independent reader reviewed the earlier draft.

## Definitions and proof

A different reader audited [d8c758b](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d8c758b39e2bbe5deb64c6be7a20ab0e507474cc) read-only. The audit covered the open equation, empty term contexts, four-coordinate typing, all default instances, closed input quantifiers in both row lemmas, masks at different tags, and the three exported declarations. The reader found no material semantic or quantifier error. The pending status in the approach file at the proof commit has been updated.

The indices for the input constructor are zero based. Index 1 selects tag 2 for the zeroth element. Index 0 selects tag 1 for successors. The argument depends on neither a reverse law nor a parametric equality. The reader did not run the build. [Independent checks](../results/fibre.md) cover compilation and replay.

Both readers restrict the result to the two stated families. No reviewer concluded that arbitrary System F carriers were covered.
