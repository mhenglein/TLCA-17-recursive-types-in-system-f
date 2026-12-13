# Review of arbitrary successors at N(W)

13 December 2026 · [C044](../research/claims/C044.md) · [issue 53](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/53) · [submitted argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/58ca146c276f8ede4ba3653db2493dbc70926feb/results/child-transform/direct-call.md)

## First reading and objections

A separate internal reader reconstructed the mathematical argument from the problem and proof without opening Lean. The reader found the two transfers coherent and no counterexample to the neutral subterm test. The reader treated the proof as conditional on spelling out the following obligations. These were substantive objections.

- **Scope.** The proof in Sections 89, 92 and 93 fixes the universe of ambient typed terms modulo conversion. Every argument uses finite support, even when quantified over a larger context. Inertness is given for all available names or the indicated special applications. A local free variable need not have the same assignment as a bound variable tested at the same ambient type.
- **Restoring a choice.** The inclusion from the reduced word test to the full test requires the normal-form argument at A. Dropping a test alone goes the other way. The paper now proves both directions, then shows that at a retained answer choice a full handler passes the reduced test by promoting the reader values. This does not assert that every word passes every full test. A word can reach the forbidden answer at Z.
- **Two comparisons.** The stop relation now has a displayed definition. The barred input has type V[N/A] and tests eligibility of a left value. The actual right argument is c₀:N. When V=A this is exactly the available total relation. The data comparison requires the original restricted choice at X,N to remain when adding the total choice. Only the added choice is removed. A fresh seed identifies a function, then a fresh atom and its term variables identify the right word. The same specialized handler appears in both comparisons.
- **Dependencies.** Section 92 gives the arguments for the n and u heads directly. The n case needs both laws. The u case needs just the successor law. Section 93 invokes Section 90 at answer W with p:P(O) still free. [Head](../formal/FrontierResearch/ChildTransform/Head.lean) and [Point](../formal/FrontierResearch/ChildTransform/Point.lean) use these respective hypotheses.
- **Tests.** [E003](../experiments/records/E003.md) consists of program controls. [DirectCall](../formal/FrontierResearch/ChildTransform/DirectCall.lean) proves the abstract three-test implication. Its toy witness uses Boolean handlers and a trivial word predicate. It shows the premises are consistent in an abstract structure. It cannot justify the missing System F transfers.

## Scope after revision

The proof still relies on [normalization, subject reduction and untyped confluence](../sources/child-transform.md). I checked that the fresh X,x,w are chosen after the handler and base are fixed, that y=g is retained by the total choice at A, and that a compound type containing X still has its choices. A single fixed protected atom in the last comparison would not justify η. Every proposed right word has finite support, leaving a fresh atom and fresh arguments.

The two comparisons now have explicit mathematical definitions and derivations. The request for a complete mechanization of the comparisons is open. The result is recorded as an ordinary argument at this particular carrier with [partial formal evidence](../results/direct.md). It gives no uniform answer for all carriers. There is no external review claim.

In a second reading the mathematical reviewer accepted the two comparisons under the cited results, subject to one final point. All free names in the witness arguments R,D,y must get replacements, even if absent from L and the first invocation. Section 93 now assigns each of them on the combined support and specifies the one word left free. The designated test atoms are introduced after the witnesses. Sections 92 and 93 identify the earlier Section 22 model argument and Section 90 endpoint explicitly.

## Independent Lean reading

The independent definition reader at [22fcaa9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22fcaa9f167f2e02fa0300b1884f991b721cdff5) confirmed that the [direct reduction](../formal/FrontierResearch/ChildTransform/DirectCall.lean#L15) and the two other heads are statements on actual terms. The [abstract handler result](../formal/FrontierResearch.lean#L1494) assumes the normal-form facts, typing transfers and outer shape. The example branches on syntax and cannot serve as a System F interpretation. There is no formal exclusion of all pairs of cases at the fixed N or of all successors for general reader types. I agree with that limit. The formal declarations are separate evidence for parts of the paper theorem.
