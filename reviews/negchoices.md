# Review of negative type choices

13 December 2026 · [issue 48](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/48) · [C038](../research/claims/C038.md)

## Definitions and proof

An independent Codex reader inspected [9ab9bb5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9ab9bb573cb9503bed5710848ceddc6aeda2771d) against deff940 and the original sources, without building the code. The reader accepted the restricted exclusion. [Grammar](../formal/FrontierResearch/NegChoices/Grammar.lean) and [Path](../formal/FrontierResearch/Arrays/Path.lean) implement the three grammars, including negative choices below further domain pairs. The fixed tests, witnesses, isolated tuple and comparison form a mutual induction. Both moving choices and a common alphabet are needed. The stage and eventual threshold in [noBand](../formal/FrontierResearch/NegChoices/Sparse.lean) are in the correct order. The extended degree measure preserves the older results. The raw equation contains the identity and actual recursive call, with the operator typings separate.

The reader requested retaining the limited carrier grammar and the difference between a model counterexample and a program. They left the combined audit, ledger, publication and replay to the integrator. See [verification](../results/negchoices.md).

## First mathematical reading

An independent Codex reader started with [the original question](https://tlca.di.unito.it/opltlca/problem17.pdf) and read the article without Lean or earlier reviews. They reconstructed the mutual induction, uniform word bound, query transfer and accessibility contradiction. They distinguished the failure for the intervening positive type from a definable counterexample.

They objected to Section 82. At a single position a function y can return bottom at bottom and greatest at another input. Thus empty extraction alone would not make y pass a scalar arrow test. The reader withdrew the objection on checking Sections 66 and 81. The proof needs full membership of the isolated tuple. At every application its main value remains empty and one auxiliary coordinate per copy is enough for its support. The full test imposes no restriction on the contents of that coordinate. Empty extraction then gives the band test at the original stage by induction. See [Single](../formal/FrontierResearch/NegChoices/Single.lean), [Isolate](../formal/FrontierResearch/NegChoices/Isolate.lean) and [Comparison](../formal/FrontierResearch/NegChoices/Comparison.lean). The paper now spells out the distinction. No remaining objection to that step.
