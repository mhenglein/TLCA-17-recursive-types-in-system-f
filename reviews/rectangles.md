# Independent readings of the receiving binder proof

13 December 2026 · [issue 21](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/21)

## Paper first

A fresh reader opened [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) first and then only [the paper](../paper/one-test.tex). They reconstructed the witness path, the count on independently parameterized rows and the transfer to the two program pairs. They found no counterexample. They considered the initial text too compressed to accept without the following changes.

- Section 11 now specifies the external context by renaming and deletion, or equivalently by removing the index shifts on free indices only.
- Section 14 defines the direct inputs and counts below intervening quantifiers. It distinguishes the finite list L from the possibly infinite family at each tag. The argument names both stages for fixed instances, applies variance to identical choices, and proves containment of M for every local assignment by induction.
- Section 15 treats closedness in an arrow test as a Cartesian product. The left and right lists of extra values have the same length and vary independently. The projection proof applies only to lifts of binary candidates.

The reader checked two revisions. On TeX SHA-256 `1a34551ce1f89775abe7f702182f16025477ae3a082fbaf7b9833157b7f2f214` they confirmed these corrections and had no remaining blocking objection. They suggested repeating “lifted” before “candidate” at the end of Section 15. The paragraph already specifies the lift. See the [companion review](halving.md) for the distinction between the families.

## Lean and definitions

A different reader checked [the original question](https://tlca.di.unito.it/opltlca/problem17.pdf), the [source bridge](../sources/geuvers.md), [notes](../notes/rectangles.md), definitions, shared helpers and four exports at [43037cd](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/43037cd0122a561729ae7d4e3885ef615527f5b6). They did a static review. The [kernel check](../results/rectangles.md) is separate.

They found the uniform count and the application argument sound. They specifically checked independent choices in `FiniteRows.quantify`, the implication for arrows, `extraTests`, `uniformType`, retention of pairs in `Spine.cover`, variance, comparison across lists and extraction of a single bound and list. The proof uses raw conversion soundness on the open law. It needs no opposite composite, surjectivity, parametricity or observational equation.

The reader questioned the wording of the comment at `map_site_required`. The outer disjunction says that **one of the two programs** has a failing site. Within that program the [definition](../formal/FrontierResearch/Rectangles/Sites.lean) recursively descends to a single application, with a derivation of the receiving type and the negation of `supported`. Since `supported` is a disjunction, all three alternatives fail together at that site. I retained that reading in [C017](../research/claims/C017.md). The programs need not both have a failing application. This is a necessary condition for a solution and gives no converse.

The reader also noted that the proof-only branch lacked the ledger and paper update. They accompany this record. The exact 1999 translation clauses remain an open source check.
