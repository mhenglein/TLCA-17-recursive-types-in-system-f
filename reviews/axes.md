# Review of the count for inverse maps

13 December 2026 · [issue 32](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/32) · [proof c099e61](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c099e61f9358d3705e006999ad6799b360121482)

## Independent mathematical reconstruction

A fresh reader read the [two statements](../sources/isomorphism.md) and the paper before seeing any formalization. The reader did not consult Lean. On the initial manuscript `ac17304`, the reader recovered the order isomorphism from open equations, reconstructed the characterization of Qᵢ and Eᵢ by primality and the rejection tests at a term argument or a final variable. The reader derived both inequalities and the nonisomorphism, but judged the first draft too compressed.

The reader asked for precise indexing and padding of token positions, the splitting and primeness proof, the substitution step with only one tag, and explicit scope for nonempty membership. Sections 31–32 now give the coordinate recursion, the equivalence with entailment and the finite intersection step. They keep the same tags throughout, specify the candidate for the nonempty witnesses, and justify compound instances and substitution. Theorem 20 and the last paragraph specify empty term contexts.

On rereading revision `83b0b72` the reader requested the finite-height induction on both token tails, explicit exclusion of arrow domains and an explicit choice of L also at later rejection steps. The revised proof includes all three. The universal witness is checked against every candidate. The reader rechecked `ff88aa9` and found no remaining blocker.

## Independent definitions and proof review

A separate reader checked the questions, the retraction source and the Lean definitions and proof at c099e61. The reader found no flaw in scope, transport, the open equations, the controls or the count. The reader requested three clarifications. Values must be closed under entailment. The inverse equations correspond to identities on composites by abstraction in one direction and application in the other. The [conversion relation](../formal/FrontierResearch/SystemF.lean) admits raw congruence, with typing required separately for the two maps. All three points are explicit in the revised proof. The comparison with composition is a paper argument.

## Attempt to extend the argument

An independent critic gave a finite obstruction to inferring preservation of intersections from an order embedding. Send each of two singletons to a distinct marker together with a shared marker. Extend by unions and decode by keeping the distinct markers. The empty set maps to the empty set, but the two images intersect in the shared marker. The maps are monotone and continuous and compose to the identity in one direction. This counterexample concerns an abstract order. It gives no term of a required type. The critic's further suggestion that preservation of intersections alone might suffice has no proof here. It was not used.

The [typed counterexample](../formal/FrontierResearch/Axes/Example.lean) instead uses a two-binder type and its Scott extension. The embedding decreases the spine count. Neither example is an embedding from P(T) into T. A source reader identified Bruce and Longo's prior result. The integrator checked the attribution via Di Cosmo's tables, with access limits in the [source note](../sources/isomorphism.md).
