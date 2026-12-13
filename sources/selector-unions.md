# Increasing unions at the two-input selector

13 December 2026 · [issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) · [C041](../research/claims/C041.md)

Apply [Mendler 1987, Figure 3.1](mendler.md) as presented by [Spławski and Urzyczyn 1999, §2.5](icfp99.md). The equation has both function arguments and a variable input. [Problem 21](https://tlca.di.unito.it/opltlca/problem21.pdf), last paragraph, suggests a separate conjectural implication about polymorphic retractions. [Régnier and Urzyczyn, pp. 2–3 and 13–15](https://arxiv.org/pdf/cs/0212005#page=2) do not supply that implication as a theorem. Our result uses more hypotheses than one retraction.

The mixed variance method has substantial prior work. [Pitts, Relational Properties of Domains, Theorem 4.16, pp. 77–78](https://www.cl.cam.ac.uk/~amp12/papers/relpod/relpod.pdf#page=12), 1996, treats an admissible action on the minimal invariant. See [the source comparison](components.md) for its assumptions. This proof uses a specific pair of predicates and explicit finite approximations on tokens. It does not presume that every System F candidate is closed under increasing unions.

The [two projections](../formal/FrontierResearch/ProperSubtree/Selector.lean) still refute arbitrary-union closure. A finite set of possible outputs at fixed arguments makes an increasing sequence attain its union. The [cut](../formal/FrontierResearch/SelectorUnions/Cut.lean) approximates both inputs at the same depth. The closure and approximation arguments are proved directly for this policy. The [literature record](README.md) and [recheck for this edition](negchoices.md) are limited by source and index coverage. No claim of priority.
