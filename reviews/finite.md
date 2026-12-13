# Independent review of Theorem 30

13 December 2026 · [issue 41](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/41) · [paper](../output/pdf/one-test.pdf#page=52) · [proof at 2b3a306](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2b3a30611c96e5840511b4677df662570c178585)

## First reading before Lean

A fresh reader used [the question](https://tlca.di.unito.it/opltlca/problem17.pdf) and the paper alone. At LaTeX SHA-256 `0abe76a994a6fda7c500c837bafd05a7faec3920478d781a933b3c926ed0080d` the reader reconstructed rigidity, the four tag choices, per-family omission, the probe test and the self-child contradiction. They objected that the written proof compressed the policy, the direction of transfer and the quantifiers. They requested explicit use of the result tag O, the role of the two unused handler arguments, monotonicity of the observation, and the scope of F.

The revised §§52–55 specify exactly which tags can be used inside a family. They show that a passing J argument transfers from small to large and choose b only after fixing f in the missing test. The same handler transfers from large to small. Section 55 chooses O for the result. The reader rechecked the [revised paper](../paper/one-test.tex) at `e65002f470f56f4457fd26097a21f3095e18d865788e31477aa390f16ca5fdfc`, found the objections resolved and confirmed the partial scope. In particular the ground token entails every token, so H dominates the term inputs.

For the suggested extra detail, candidates never occur in the raw computation. In §51's step use the test from §55 with hᵢ replacing e, separately at each Tᵢ. For rigidity, each suffix beginning inside Pᵈ(B) refers to B or is a detached variable. The domain after ∀B and the whole J refer to X. The two remaining arrow domains of V either mention X or are X, and each suffix of V ends at D. The binder ∀X therefore leaves D free, as does the body of ∀D. See [shape](../formal/FrontierResearch/Finite/Family.lean).

## Independent definition and proof review

A different reader checked the original statement, source evidence, revised paper and Lean definitions. They confirmed the four allowed tags, [private policy](../formal/FrontierResearch/Finite/Policy.lean), [family-specific deletion](../formal/FrontierResearch/Finite/Count.lean), [transfer](../formal/FrontierResearch/Finite/Transfer.lean), and [exclusion](../formal/FrontierResearch/Finite/Exclusion.lean) against the stated scope. The handler uses bottom at X because every candidate contains it. Total is specifically available when choosing X to test the probe. The outer pair retained for the final transfer is the one for D. Within the handler we keep an arbitrary smaller-test pair for X.

The reader agreed that raw conversion, with typing required of the original programs, suffices. The handlers are witnesses in the model. No claim of System F terms computing the test is needed. The reviewers worked independently without running builds. The [formal checks](../results/finite.md) were separate. This is an internal review, with no claim of external acceptance.

## Independent attacks and replies

Two readers tested the proposed count before seeing the proof. Both observed that, for any one word of tags, varying f over constant families allows as many different replies as there are codes. The second also gave the typed example that applies f to X and x and then to copies of the polymorphic identity at its own type. These observations are valid. The inference that transfer therefore fails reverses the quantifiers. We first fix f in a challenge to membership of z at Q, and only then select a code to remove. The first reader accepted this point on rechecking. The second objection is recorded here with our response. The proof also needs exactly four choices of the first letter A. The rest of the types need no distinct tags. Arbitrarily many different *values* can occur as answer codes.

A further suggestion was that a single f could still store different codes at different term inputs for one word. That works for some candidates for B. In this proof B has candidate Q. Every tag admits total. Applying f to H at every input on this word gives bottom or a single code. Distinct codes at other passing inputs would require that value to contain two different keys by monotonicity. [The actual lemma](../formal/FrontierResearch/Finite/Count.lean) retains one family when removing a color. It does not bound all families at once.

For carriers with a proper closed subtree, one reader suggested tracking every closed subtree and recording completions of open patterns. For a closed substitution that can result in N, each variable used must indeed receive a closed subtree of N. This observation does not by itself prove raw βη soundness at arbitrary semantic environments or show that the candidate of each pattern at N contains w or a probe. We did not rely on the proposed extension. The [collision](../formal/FrontierResearch/Finite/Tag.lean) refutes the unchanged transformation.

## A limit and a proposed repair

Add an input B→B after the family in Jᵈ. In the current Q a semantic function can send each listed code to the next cyclically and send bottom to bottom. On arbitrary inputs use all consequences of the next keys for the listed keys present. This finite positive operation maps Q to Q and fails to preserve every single-code deletion, since a predecessor is kept. Thus the argument for keeping the same inputs in [liftQuery](../formal/FrontierResearch/Finite/Transfer.lean) breaks. This does not show that the equation holds.

A proposed relation would retain the code in the first coordinate, with an additional coordinate for each possible answer. An independent reader checked a version with two distinct nonbottom Boolean values. The reader also noted that two constant functions can require two different answers, so the count must allow for each function individually.

A simpler variant puts bottom in every extra coordinate except the one selected by the answer, and a fixed nonbottom value there. Include an all-bottom row. If a tuple of endomorphisms of this relation sends a row lacking marker j to the row for j, then its j coordinate already returns the marker on bottom. Hence the output at the all-bottom row is the row for j. At most one deletion can fail per tuple. This observation is a proposed next step only. It needs a proof that the original programs, the step and both probe tests can use the same relation.
