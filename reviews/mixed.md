# Review of two simultaneous selector predicates

13 December 2026 · [issue 52](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/52) · [C043](../research/claims/C043.md)

## Mathematical reading

An independent Codex reader started with [the original question](https://tlca.di.unito.it/opltlca/problem17.pdf) and reconstructed the [mixed argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0a85e3c44b848691dbf85c03fbfea62bc01ecc21/notes/mixed-selectors.md). They reported inspecting selected Lean declarations as well, so this review does not certify a completely separate paper-only reading. They checked the variance argument, stabilization of the upper predicate, recovery of closed values, the unconditional intersection on partial tags, admission of open instances, and the final contradiction. They found no counterexample. No builds by this reader.

One qualification about the report matters. With both keys present the two key branches are already available. The common part is indispensable when neither key is visible, as [keyLoss](../formal/FrontierResearch/MixedSelectors/Boundary.lean) shows. It remains harmless when keys are visible. No arbitrary-union closure is assumed.

The reader noted that the preceding [Theorem 37](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/0edce84364420a300a5dbde955aaedfadb403841/output/pdf/one-test.pdf#page=68) covered only K. The new statement, two worked carriers and proof are [Theorem 38](../output/pdf/one-test.pdf#page=71). The earlier theorem keeps its meaning.

## Source and formal reading

A separate Codex reader compared [the joint revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/efd5e5345df4992741efbff814768cfe95a063bf) with the original question and the source rules. They checked the distinct closed fillings, the de Bruijn shifts in the option program, the pattern under two binders, the unsafe receiving binder and the admitted instances in both policies. The [law](../formal/FrontierResearch/Algebra/Law.lean) uses an open result type, identity map back and the actual recursive call. They found no index or type error.

The reader required separate typing hypotheses and explicit use of raw conversion. [Conv](../formal/FrontierResearch/SystemF.lean) allows untyped intermediate expressions. Both η rules lift the function, so the variable is fresh by construction. The stronger negative conclusion rules out a typed conversion. The proof is conditional on finiteness, closure, the sign test on negative binders and the two-component restriction. The source-to-law step is mathematical. The claim does not cover arbitrary retractions or settle the source question. See [checks](../results/mixed.md).
