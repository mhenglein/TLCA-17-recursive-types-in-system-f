# Negative type choices in ordinary arguments

13 December 2026 · [issue 48](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/48) · [C038](../research/claims/C038.md)

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf), p. 1, distinguishes Mendler’s recursive types from the inductive construction. Theorem 36 uses the step of [Mendler 1987, pp. 26–28, Figure 3.1](mendler.md) and [Spławski and Urzyczyn 1999, pp. 4–5, §2.5](icfp99.md). The map X→N is tested at the identity and the recursive call is used on the same value as in [the earlier comparison](diagonal.md). Corollary 17 of the latter paper concerns β alone for Fold and Unfold. The βη question is separate.

Three polarity tests have different roots. Source positivity is counted from F(X). The test of [C031](../research/claims/C031.md) inspects a receiver at a type application. The new grammar counts from each H in the proposed target type N. A negative choice in H neither changes F nor restricts the allowed type arguments of the programs.

The concrete model extends [the earlier estimates](arrays.md). The bound, closure condition, counterexample and larger grammar here are arguments of this project. The [published history](README.md) records priority limits. A recheck of the problem entry and searches for recent System F retractions, TLCA 17, Mendler and βη definability, including preprints and Lean repositories, found no verified general settlement. Index coverage is incomplete. No priority claim.
