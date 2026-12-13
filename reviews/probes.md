# Review of the tests at distinct types

13 December 2026 · [issue 38](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/38) · [proof d07d750](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d07d7508367b4de1f7065e97fd7a583787afe0e7) · [results](../results/probes.md)

## First reading without Lean

The paper reader started from Problem 17 and the manuscript. They first objected that applying the first argument z to a type would be ill-typed. A source step at F(X)=X receives a map X→N. The first draft reused the letter K for a different type. Section 48 now writes V for the carrier's own argument, called Mixed.K in [Lean](../formal/FrontierResearch/Probes/Mixed.lean). It takes z at J(X). Expanding the constructor gives U(w)=h[N] q U bottom. This calculation uses no r. The reader withdrew the objection on the revised proof. Theorem 27 is a failure of the proposed inference only.

For Theorem 26 the reader found no remaining conceptual objection and requested two clarifications. The width comparison is strict for every literal compound type argument in c. Only the chosen spine tags count against the number of private tests. Universal binders inside inputs can still be tested at the omitted tag. Section 47 now spells out their separate treatment by induction and variance.

## Definition check

A separate reader compared the formal statements and source law. They first objected that the conversion had been fixed to P. They withdrew the objection after unfolding [under, foldAt and Law](../formal/FrontierResearch/Algebra/Law.lean), [ident](../formal/FrontierResearch/Split.lean) and [recursion](../formal/FrontierResearch/Interaction/Live.lean). The two raw variables are p at index 0 and g at index 1. The identity is polymorphic. No occurrence of P is present. Their check at F(X)=X gives the step ∀X.(X→N)→(X→Y)→X→Y and the constructor N→N. Compare the separate [endpoint typing at G](../formal/FrontierResearch/Interaction/Rule.lean).

Conversion acts on raw terms. The separate typing hypotheses on c and r allow even unrelated a and f. For the source theorem take a=F(N) and f=F(X) under Y,X. Exclusion at more choices includes this instance. The paper now identifies where F enters. The reader also checked the fresh types, variance argument, typed controls and scope of the failure. Review was by reading. See [checks](../results/probes.md) for the separate clean build.

## Independent attacks and limits

One reader pointed out that ∀D.I with I = ∀B.B→B does not accept the restricted probe at the outer binder. Even with D assigned the total predicate, the inner binder can choose the bottom-only predicate. This is why the outer binder in Theorem 26 must own the final variable. It is insufficient that N starts with a universal. This attack did not eliminate proper patterns in r. The [previous counterexample](../research/claims/C031.md) explains that difficulty.

A second reader tested the raw value that sends a handler k a value at ∀B.(B→A)→B returning H only at a single private tag. The value passes when that tag admits just the total predicate and fails the larger test, using k that applies its argument at that tag and bottom. The proposed sign description of B was inaccurate. B is positive both at the final variable and under the two domains. Thus this is a failure outside the condition, but not itself a mixed-sign example or a witness from a typed constructor. It also addresses a single tag. [Theorem 27](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/79e3019b6e2ef21da3011fed1d7e4c519bee35a4/output/pdf/one-test.pdf#page=48) covers all those further requirements.

The two attacks and two reviews were internal. No resolution of Problem 17 follows.
