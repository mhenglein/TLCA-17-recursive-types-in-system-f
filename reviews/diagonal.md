# Review of the exact carrier test

13 December 2026 · [issue 37](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/37) · [proof ad12361](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ad12361ed6ff9c0b0bc56bb124f53823f2d1278e) · [checks](../results/diagonal.md)

## First reader

A fresh reader opened the [original question](https://tlca.di.unito.it/opltlca/problem17.pdf) and [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/f46116274f28554d3fdbe629e917dc6d91f0f924/output/pdf/one-test.pdf#page=42) before any Lean. The reader reconstructed the typed premise, exact tags, restricted candidates and the step producing an accessible tree that is its own child. The conclusion recovered was a necessary condition. The reader kept the remaining programs open.

The first reading flagged a possible unconditional inference that j H = H. That needs success of the test on j. Section 44 now makes the assumption explicit and uses closure under entailment. [The formal inference](../formal/FrontierResearch/Diagonal/Loop.lean) already takes both observations as premises. The reader also asked for precise definitions of the application and subtree tests, the closed substitution formula, a complete variance argument with shadowing and final variable, the transfer between policies, justification of reusing the tree predicate and the typing calculation for U. Sections 42–45 now give these arguments.

The second reading confirmed that the branch, substitution and tree issues were addressed. The reader still wanted an explicit polarity convention, the argument from a proper match to a closed subtree and the exact unrestricted pair at a safe binder. The last revision gives the sign recursion again on page 42, the local lemma on page 44 and the path to the substituted tree on page 45. The integrator checked these additions against [variance](../formal/FrontierResearch/Diagonal/Receiver.lean), [transfer](../formal/FrontierResearch/Diagonal/Transfer.lean) and [the subtree proof](../formal/FrontierResearch/Diagonal/Carrier.lean). No change to the formal statements.

## Independent definition and proof review

A second reader checked the original question, the [source comparison](../sources/diagonal.md), all nine exported statements and the formal dependencies. The reader confirmed the recursion type, open equation with the actual identity, local typing judgments, structural tags and all four raw conversions. The proof of accessibility uses neither parametricity nor uniqueness. The reader found no proof gap and confirmed the separate failures in the iterator and the proper pattern. Neither reviewer ran a build.

The reader noted that the generic raw equation does not impose the source's input-type equality. The paper takes c : F(N)→N and an expression F with at most X free. The general proof only uses bottom for the input. One scope suggestion mentioned free type parameters. To be precise, [the actual exports](../formal/FrontierResearch.lean) assume `n.ok 0` and closed program typings `Has 0 []`. The carrier is closed. The step argument in the more general theorem is under both Y and X. No theorem about arbitrary external type parameters is asserted here.

## Separate attacks

One reader independently produced a proper match at N = ∀D.I, A = ∀D.Z and Z assigned the code of I with candidate {bottom}. Here I = ∀B.B→B. A value returning the polymorphic identity at every tag passes N and fails A. The greatest value fails A too. The integrator checked the calculation and [formalized a different example](../formal/FrontierResearch/Diagonal/Pattern.lean) with a failed application as well as a missing sufficient condition.

A second attack confirmed the [iterator counterexample](../formal/FrontierResearch/Diagonal/Failure.lean). Adjoining more forbidden values does not justify the literal instantiation. If every forbidden value fails N, permission for the interpretation of N still requires w to pass it. The attack also suggested the iterator argument and [finite word example](../notes/prefix.md) would rule out multiple private probes in general. The integrator does not accept that extrapolation. The iterator step actually needs a ground observation on the supplied function at H. A probe requiring a different tag need not give that observation. The word example addresses different predicates. A change of available tests still needs a proof.

Both reviews and both attacks were internal. Two earlier exploratory attempts without usable reports contributed no evidence.
