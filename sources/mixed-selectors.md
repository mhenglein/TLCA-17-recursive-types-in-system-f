# Comparing two closed components with the source rule

13 December 2026 · [issue 52](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/52) · [C043](../research/claims/C043.md)

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf), submitted by Urzyczyn in 1999, asks about recursive types in the sense of [Mendler 1987, pp. 26–28 and Figure 3.1](mendler.md). The step of [Spławski and Urzyczyn 1999, §2.5](icfp99.md) has two maps. [C031](../research/claims/C031.md) gives the resulting open equation at a closed carrier in the System F fragment. The restrictions on detached subtrees and negative binders are hypotheses on a proposed carrier in this test.

The earlier [component comparison](components.md) and [selector comparison](selector-unions.md) give the connection to Pitts's use of paired predicates in recursive domain equations and the limits of that analogy. The present proof solves two equations indexed by literal type syntax in the [token model](../formal/FrontierResearch/Model.lean). Its bounds, intersection at a partial tag and actual substitutions are proved directly. There is no use of a parametricity equality as conversion.

The [option specialization](stream.md) is a positive source operator. The examples show that the hypotheses on the two typings can hold, even with an inhabited carrier in the option case. The exclusion uses the full equation. The conclusion about definability is restricted to these proposed representations. See the [search limits](README.md). No priority claim.
