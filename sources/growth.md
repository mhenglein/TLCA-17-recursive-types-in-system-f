# Higher-order tests and the original recursive rule

13 December 2026 · [issue 44](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/44) · [Theorem 32](../output/pdf/one-test.pdf#page=60)

## What the theorem tests

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) is Urzyczyn’s 1999 question. We use the recursive rule in [Mendler's Cornell thesis, Figure 3.1](mendler.md) and [Spławski and Urzyczyn, 1999, §2.5](icfp99.md). The [full open equation](diagonal.md) supplies both the map back to the carrier and the recursive call. Theorem 32 specializes this test to a family of closed representations. The grammar B or S→S specifies arguments inside each representation. It places no order bound on the source operator or on the instances used by either program.

The inductive construction and the β-only obstruction for Fold and Unfold do not settle this rule. The [retraction test of Régnier and Urzyczyn, pp. 2–3](https://arxiv.org/pdf/cs/0212005#page=3) motivates the first part of the paper. Here the contradiction uses the recursive call as well. We make no assumption about whether mutual polymorphic retractions imply isomorphism.

## Precedents and search limits

Testing all later stages is a standard idea from Kripke logical relations. See [Mitchell and Moggi, LICS 1987, abstract](https://lics.siglog.org/1987/MitchellMoggi-KripkeStylemodelsfo.html) on typed lambda models and [de’Liguoro, LIENS 96-7, January 1996, §3, printed pp. 10–12](https://www.di.ens.fr/reports/1996/liens-96-7.A4.pdf#page=12) for related definitions, including the discussion of Jung and Tiuryn and O’Hearn and Riecke. The latter concerns PCF. Neither completeness nor definability in those settings is used as a premise here. Our [typing argument](../formal/FrontierResearch/Growth/Typing.lean) checks impredicative instantiation directly. The bound on the extracted tuple and the probe argument are proved in the present repository.

On 13 December 2026 I rechecked the problem entry and searched for Mendler, recursive types, System F, βη, TLCA 17, polymorphic retractions, recent preprints, Kripke relations and higher-order definability. See the [previous GitHub and citation checks](rows.md). The [recent formal work on TLCA 5](finite.md) concerns typing the same raw term. A translation here may insert programs for the new operations. I found no verified resolution of the original problem in these checks. Search coverage is incomplete and supplies no priority claim.
