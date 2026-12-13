# Review of simultaneous observations

13 December 2026 · [issue 42](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/42) · [C035](../research/claims/C035.md) · [proof tree](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/463430dc84df58ef94716f40be1837462657833e)

## Independent paper reading

A fresh Codex reader read [the original question](https://tlca.di.unito.it/opltlca/problem17.pdf) and the [LaTeX](../paper/one-test.tex) alone. The reader stayed outside Lean, issue history, previous reviews and project notes. The first reading reconstructed the type transformation, a tuple for each answer, the bound by the number of words, the common deletion and the accessible-tree contradiction. The reader tested the empty list, B, B→B and ∀Z.Z→B, and found the two inhabitants at F(X)=X well typed.

The reader found the first text insufficient as a finished proof. I retained the seven objections below.

1. The tuple model needed its order, closure, operations, synchronized type arguments, substitution and conversion. Sections 56–57 now distinguish the individual interpretations of raw terms from the relation used for typing.
2. The row indices and ground-token test were ambiguous. The indices include open de Bruijn type trees. Section 43 separates their keys. The ground token entails all keys and cannot occur in a single code.
3. The missing-coordinate argument needed induction. Section 57 now tracks the residual functions down the path, comparing bottom to bottom at B, using the greatest value after the same tag and preserving inclusion at each application.
4. There is no deletion fixed for all handlers. Section 58 fixes one handler, retained X pair and all actual inputs before choosing a common deletion.
5. The probe must enter the structural relation at N before that relation is allowed and typing of the transformed constructor can be applied. Section 58 gives that order explicitly.
6. The step now specifies the main-coordinate guard and node, bottom in every other coordinate, the answer test at the fresh result variable and the equation at bottom.
7. Section 59 gives finite positive witnesses for the semantic selectors, packed words, guard and applications. These functions are used only in the model.

The reader rechecked the repair and asked for the number of letters read by each packed input, a proof that it passes, and explicit explanations of the diagonal tag and greatest value. Sections 57 and 59 include these. The reader then rechecked the final source SHA-256 `f92a24d4cd516661c2584b3fbf7e2738aba2cc00408a15a1df02390dd8c08ec8` and accepted the restricted result as self-contained. Optional suggestions concerned notation for constant tuples and spelling out the finite abstractions. Section 57 defines the repeated tag in words and Sections 55 and 59 describe the construction.

## Adversarial check of the boundary

A separate Codex agent inspected the higher-order example during proof development. It found the semantic obstruction in the new code and suggested requiring validity as more answers are admitted. This is a check of that witness, not an independent discovery. Two technical details matter. [The alarm](../formal/FrontierResearch/Rows/Boundary.lean) detects the **ground token**. A nonempty code alone cannot trigger it. The output on success is greatest on the main coordinate and bottom elsewhere. This excludes membership even in the full palette. The detector itself is legal only because the deleted input is absent. [Issue 44](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/44) explores the proposed repair. No definability of the detector is assumed.

## Independent definition and source reading

A different Codex reader checked the final draft against [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf), the R rule and the definitions. The reader confirmed the following points without access to the earlier review or issue discussions.

- Section 42 matches [the recursion type](../formal/FrontierResearch/Interaction/Live.lean) and [the open law](../formal/FrontierResearch/Algebra/Law.lean). The latter uses [raw conversion](../formal/FrontierResearch/SystemF.lean), with typing of both programs imposed separately. [Transport](../formal/FrontierResearch/Finite/Conversion.lean) and [semantic typing](../formal/FrontierResearch/Rows/Typing.lean) make no claim that the transformed syntax is typable.
- [Path](../formal/FrontierResearch/Rows/Path.lean) has exactly the stated grammar. [Count](../formal/FrontierResearch/Rows/Count.lean), [Gather](../formal/FrontierResearch/Rows/Gather.lean) and [Transfer](../formal/FrontierResearch/Rows/Transfer.lean) match the exponents and use a common deletion after the inputs are chosen. The [handler](../formal/FrontierResearch/Rows/Handler.lean) also works when the list is empty.
- The [criterion](../formal/FrontierResearch/Rows/Criterion.lean) and [exclusion](../formal/FrontierResearch/Rows/Exclusion.lean) justify the observation on the actual identity and the contradiction at the main coordinate. Nonvacuity is asserted at X. The two [negative](../formal/FrontierResearch/Rows/Unary.lean) [controls](../formal/FrontierResearch/Rows/Boundary.lean) are semantic.

The reader reported no substantive gap. Two documentation points concerned the independent constructor input and step body in Lean and a direct link to the transport lemma. The [Lean guide](../formal/README.md#first-order-functions-of-the-answer) now states this strengthening and gives the link. The readings were internal, without external peer review. Neither reader performed the [kernel checks](../results/rows.md). No verdict extends to all carriers.
