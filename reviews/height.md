# Independent checks of constructor descent

13 December 2026 · [issue 23](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/23) · [Lean revision 671ccf1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/671ccf10f5206c2f7da336fe0773d03eca634fe1)

## Reader of the mathematics

An independent reader first read the [original problem](https://tlca.di.unito.it/opltlca/problem17.pdf) and then the [paper](../paper/one-test.tex), without opening Lean. The reader reconstructed the marked tree, the candidate containing bottom, the equation for arbitrary inputs and the induction on the accessibility of the image under R. The reader also recovered strictness from exclusion of a self-loop and the absence of a passing upper bound from finite positive support. The iterator illustrates the limit of the test. No fatal counterexample reported.

The reader requested clearer definitions of accessibility, closed subsets, private projections and the use of a semantic step, explicit monotonicity and positive support, the partial scope, and the projection used to refute the trial. Two clarifications required checking against the definitions.

- Restricting all predecessors to closed values would weaken [the formal statement](../formal/FrontierResearch/Height/Transfer.lean). The relation even allows subsets that are not closed. The proof applies arbitrary subsets only in monotonicity and accessibility. The typing argument and β evaluation still use closed inputs.
- The suggested last-argument projection would not have type G(Y) even at Y = P(T₀). Its result at X would have type P(X). [Height.Iterator.select](../formal/FrontierResearch/Height/Head.lean) instead uses raw substitution with annotations I. This is valid because any typed conversion would also yield raw conversion. The proof never uses the projection as a typed step.

The revised Sections 17 and 18 specify the least class, the guard tokens, the two inclusions, the finite positive support for the composite, and the raw projection. The guards read at fixed principal tags, even if another allowed tag contains both guard tokens. The candidate for X need contain only bottom. The **total** candidate used for B admits every closed input.

## Independent definitions check

A separate reviewer read Problem 17 first, the 1987 thesis scans pp. 26-28, the source note, the working problem, all seven Height modules and five exported statements. The reviewer found the conditional argument coherent. [Figure 3.1](../sources/mendler.md) uses a general positive body. We specialize only its least fixed point, constructor and R computation to P. The context under `Has.gen` is lifted, enforcing freshness. [Algebra.Law](../formal/FrontierResearch/Algebra/Law.lean) asks for raw conversion at the fresh result variable. No proof here derives a translation of the entire language.

The reviewer asked for the direction of the predecessor relation, the exact quantifiers, the status of the two controls and a distinction between strict growth and an infinite descending path. The claim and paper give these explicitly. Strict growth starts at bottom. There is no exhibited infinite downward path from any passing value. Neither concrete control rules out a general pair.

## Competing proposals and disposition

One independent search suggested that a constructor whose type has no closed inhabitants must send bottom to bottom. Take the ordinary iterator T₀. It is the one-letter carrier of [Truth.wordsFalse](../formal/FrontierResearch/Truth/Recursor.lean), so it has no closed inhabitant by typing. Yet [the iterator control](../formal/FrontierResearch/Height/Iterator.lean) gives accessibility at bottom, and C₀ bottom = bottom would make bottom its own predecessor. Thus that inference fails. Another search suggested that a data-headed body cannot expose g because C does not contain g. [The typed trial](../formal/FrontierResearch/Height/Head.lean) refutes that inference and separately fails the actual law.

The readers saw manuscript SHA-256 `640f320b31e57ed41653181187bc5c4a024ae68a18b6fb037f156dcfef3b96cf` for the paper review or the stated proof revision for the definitions review. The integrator checked the definitions, resolved the points above and read the changed pages of the revised manuscript `7b5562df6f3ee6f8b1678df4bdf86390b2b8ff0dcfb81f423a6f35fdcfef9e07`. The Lean proof did not change. See [check evidence](../results/height.md). The review is local, with no external endorsement.
