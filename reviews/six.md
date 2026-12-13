# Reading and repair of the six-input proof

13 December 2026 · [issue 16](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/16) and [issue 17](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/17)

## A failed extension

A mathematical reader checked [the first outline](../notes/six.md) without consulting Lean. The reader requested the extensionality argument and the precise rows in the lower and upper comparison. The reader suggested including bottom in the comparison. That would only work when the default response is zero. The fourth middle value needs to be the default response restricted to the omitted tag. [Section 10](../output/pdf/one-test.pdf) uses this overlap.

The reader also objected to an extension by more than one independent binder. In N = ∀B. ∀C. C → B, giving C a total candidate imposes a nontrivial condition if B has the smallest candidate. The [strict example](../formal/FrontierResearch/Six/Missing.lean) confirms this objection. Requiring unchanged tests on N is too strong. The [revised argument](../notes/prenex.md) uses inclusion. It adds equality at every tag to justify copying in the full relation.

## Semantic audit

An independent Lean reader reviewed the [first proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4db9e49c4147ffbc65a4a6374da886db6e4268d3), then the [generalization](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22cd2a53044f65c6fb00061183f866093ec74906). The reader found no material semantic flaw. The audit checked the six coordinates, eligibility of arbitrary instances, the two policy changes, the output bit forced by the other five, and the use of the open law. The second reading checked agreement under each binder, the inclusion direction in the arrow tests and the new counterexample.

The reader stressed that infinite rows were proved for the earlier four-coordinate numeral test only. The counterexample concerns the argument relation, not the whole recursive type. In the final API, `independent_argument` takes a prenex derivation and a closedness proof for N. The provisional single-binder API at the earlier commit has been superseded. Assertions marked pending during review have been updated. [Build results](../results/six.md) are separate.

## Paper first

A separate fresh reader read [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) and the mathematical paper before seeing any Lean. The draft of [Sections 9 and 10](../paper/one-test.tex) had SHA-256 `a35bdca8d2e9e4676792f225ae866c9d496a010207dfbcd190bf66b73cddb566`. The reader reconstructed the argument and agreed on its limited scope. They asked for explicit policy inclusions, simultaneous arrow induction, verification of the comparison rows and the final evaluation. The revised text includes these steps.

The reader questioned the containment of the overlap in the spike and suggested projecting to a ground bit. We retained the whole response. In this model the ground token entails every token by induction on arrow results. Thus the spike carries the greatest value. The overlap has the same guard and its payload is a subset. See [greatest](../formal/FrontierResearch/Lattice/Selection.lean) and [overlapLe](../formal/FrontierResearch/Six/Guard.lean). The revised paper makes this model property explicit. The lower comparison uses a finite witness for each observation, even though the union defining the function ranges over all private tags except the omitted one.

The final TeX SHA-256 is `90fbc8fd3cb4f82056cbab2c596b0e9ff03cf2dd69f47e51e6b8a37bbe9a5adb`. The changes after the paper reading are the integrator's. The paper reader did not certify the Lean files or a solution to the full question.
