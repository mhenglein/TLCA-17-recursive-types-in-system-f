# Existence, uniqueness and the original recursion equation

13 December 2026 · [issue 36](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/36) · [Theorem 24](../output/pdf/one-test.pdf#page=39)

## Which equation?

[TLCA Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about recursive types under βη. See [Mendler, 1987, §3.1.1, Fig. 3.1](mendler.md) and [Spławski and Urzyczyn, 1999, §§2.4-2.5](icfp99.md). The closed programs in Theorem 24 must implement R with a variable step and a variable input. The step gets a map to the carrier, the recursive function and the input at the hidden type. Dropping the first argument gives an observation into the [Proposition 3 iterator](hidden.md). The rule does not require uniqueness for maps preserving the constructor. It does not require a round trip through that iterator to be the identity.

## Earlier work

- Herman Geuvers and Erik Poll, [Iteration and Primitive Recursion in Categorical Terms](https://www.cs.ru.nl/barendregt60/essays/geuvers_poll/art08_geuvers_poll.pdf#page=7), 2007, pp. 101-114. Definition 3.1 and Remark 3.2 on p. 107 distinguish weak initiality from initiality. Lemmas 3.5 and 3.7 on p. 108 distinguish unique case from case with just a left inverse. Definition 3.8 and Lemma 3.9 on pp. 108-109 use a product of result and input. They recover iteration and case by projections. Theorem 24 uses the System F step directly.
- Their [Lemma 4.6](https://www.cs.ru.nl/barendregt60/essays/geuvers_poll/art08_geuvers_poll.pdf#page=11), pp. 111-112, assumes a left inverse for the functor formed with a family of iterators. The application on p. 113 assumes retracts for all positive type schemes. They credit Geuvers (1992), reference [4]. The constructed carrier changes. This gives no way to assume an inverse to the particular reading in Theorem 24.
- Their [Lemma 2.6](https://www.cs.ru.nl/barendregt60/essays/geuvers_poll/art08_geuvers_poll.pdf#page=5), p. 105, recalls Lambek's lemma. Initiality would make c an isomorphism. The [Bruce and Longo classification](isomorphism.md) already excludes this for G(N) and N by the total number of universal binders. G adds one. Here G acts on closed terms modulo βη by precomposition in the second branch. Identity and composition follow by expansion. Theorem 24 gives two specific maps and separates them even after any number of successors of a variable. It does not rely on the classification.
- Herman Geuvers, [Induction is not derivable in second order dependent type theory](https://www.cs.ru.nl/~herman/PUBS/IndNonder.pdf#page=13), TLCA 2001, Definition 14 and Theorem 2, author PDF p. 13. This excludes the stated induction principle for every closed number type with zero and successor in λP2. A derivation of that dependent induction principle from an R program is missing.
- Steven Bronsveld, Herman Geuvers and Niels van der Weide, [Impredicative Encodings of Inductive and Coinductive Types](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2025.11), FSCD 2025, abstract and §2, pp. 11:1 and 11:3. Their constructions use a dependent system with sums, identity types, function extensionality and uniqueness of identity proofs. Their uniqueness principles for data are additional properties. They are distinct from the ordinary term and type η rules here.

## Provenance

The search covered Mendler recursion, weak initiality, uniqueness, destructor equations, primitive recursion, induction and System F. The three PDF copies were checked locally on 13 December 2026. No PDF from these sources is distributed here. See the [discovery log](README.md) for prior searches and coverage limits. No novelty claim.

| PDF | SHA-256 |
| --- | --- |
| Geuvers and Poll | `0bc3be9a8bc1ff82d9932d9798518cd2942dd718ec97001acc17b89e643cda93` |
| Geuvers | `d588cebad1b6d4671c724bbddbe50addac63b0cdc28950457f55980072c18a3c` |
| [Bronsveld, Geuvers and van der Weide](https://drops.dagstuhl.de/storage/00lipics/lipics-vol337-fscd2025/LIPIcs.FSCD.2025.11/LIPIcs.FSCD.2025.11.pdf) | `362f07c225d27996beed5188eba95dc47b186b248f63098faf33ba456b6c6935` |
