# Review of C115

14 December 2026 · [Claim](../research/claims/C115.md) · [Evidence](../results/arbitrary-carrier/checks.md)

An independent read-only proof review checked all nine modules against C113 and C114. The review checked the quantifiers, actual row and tuple, the two projections and second intervention. It found no discrepancy. The reviewer did not run builds.

* The general condition covers every type and assignment satisfying the bounds, including each polarity of the domain induction. Transfer on a passing graph needs the indicated exchanged assignment. There is no appeal to interval identity for a full row.
* In [forces](../formal/FrontierResearch/ReplacementValues/Transfer.lean) only the encoder and decoder typings are used. The untouched computation is [C113](../formal/FrontierResearch/ErasedArguments/Experiment.lean) under the additional split hypothesis. The comparison at unequal types uses precisely the same raw remaining function.
* The proposed first repair was insufficient. After it restores the second projection the capturing decoder is used again at a new map at depth six. The strict boundary includes survival at equality.
* The two rules have equal outputs on every passing input at a replacement site by the bottom-only candidate at the zero tag. On the actual incoming raw map that test retrieves a Church pair instead. This is compatible with the type mismatch B ≠ T. Width zero suppresses the first handler and is checked separately.
* No replacement is claimed to be a closed System F program. No conclusion about the existence or impossibility of a split at matching types follows from the example.

The only new dependencies are on the recorded earlier results and the model already used there. No earlier declarations have been changed.
