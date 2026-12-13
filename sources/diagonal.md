# Exact type arguments in the open recursion equation

13 December 2026 · [issue 37](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/37) · [Theorem 25](../output/pdf/one-test.pdf#page=42)

## Which quantifiers matter?

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks for recursive types in the sense of Mendler 1987. [Figure 3.1](mendler.md) and [1999, §2.5](icfp99.md) supply the extra X→N and require the actual identity on the right side, as well as the recursive call. Theorem 25 concerns closed implementations of that open equation in explicit System F. It does not impose a bound on type instantiation. The positive source bodies include X, P(X) and G(X). The proof also works for a formal step with arbitrary body, since it never uses the input. This does not enlarge the source language.

The iterator of [1999, §2.4, Proposition 3](hidden.md) supplies the first control. Instantiating the body at X makes the counterexample especially short. Neither the result on β in Corollary 17 nor the translations using η license replacing the source by an arbitrary iterator. [The earlier cast test](../notes/cast.md) asks a separate question. The proof here neither adds a reduction rule to System F nor proves that cast extension normalizing.

## Earlier cast comparisons

- Robert Harper and John C. Mitchell, [Parametricity and variants of Girard's J operator](https://people.mpi-sws.org/~dreyer/tor/papers/harper-mitchell.pdf#page=3), preprint of 24 March 1999. Page 3 reviews Girard's type comparison. Pages 6–8 exhibit loops for a type conditional and for J′ on endofunctions. Even the equal-type rule alone is dangerous. Their rule does not inspect a reverse map.
- Andreas Abel and Thierry Coquand, [Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality](https://lmcs.episciences.org/6606/pdf#page=2), LMCS 16(2), 30 June 2020, pp. 14:1–14:2. Their cast can compute at agreeing endpoints regardless of the equality proof. That loop does not supply a map that becomes the identity in the earlier test.
- Stefano Lanza, [Non-parametric polymorphism by kinds](https://ethz.ch/content/dam/ethz/special-interest/infk/inst-pls/plf-dam/documents/StudentProjects/PracticalWork-reports/2026-Stefano-Description.pdf), ETH Zürich practical work description, §§1–2, file labelled 2026. This proposes restricting casts by kinds and investigating termination in Rocq. The description gives goals. It contains no solution of the open equation.

## Search and limits

Rechecked the TLCA text and searched for Mendler recursion, Urzyczyn, System F definability, Girard's J, restricted casts and normalization on 13 December 2026. I found no settlement in these sources. The search may miss work under other names or outside indexed collections. See the [wider search](README.md) for the prior citation and repository checks. No priority claim. Copies used for this check stayed outside the repository.

| PDF | SHA-256 |
| --- | --- |
| Harper and Mitchell | `d67e044aba908702eaa1bc1998d159e7bfb529977f2061118a5d3cc6c48ab933` |
| Abel and Coquand | `a7279158c5d217cf2fe1657a27856d2aec60337123d9b58eb77d3dfd18bc3de5` |
| Lanza | `8aea1bf7f09cc499fac66990bc297538aa0c10cfb77d509039613036969e4c1b` |
