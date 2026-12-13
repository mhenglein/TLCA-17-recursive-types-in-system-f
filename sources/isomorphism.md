# Isomorphisms and the proposed mutual-retraction argument

13 December 2026 · [A032](../research/approaches/A032.md) · [C026](../research/claims/C026.md)

## What the conjecture would supply

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf), p. 1, points to [Problem 21](https://tlca.di.unito.it/opltlca/problem21.pdf). The last paragraph of the latter concerns polymorphic retractions, separate from its matching question. A retraction there permits auxiliary term variables. Its definition imposes one identity. The conjecture says that two such retractions in opposite directions imply the existence of an isomorphism. The two pairs can be independent. The isomorphism could use a new pair.

Régnier and Urzyczyn, [§1, pp. 1–3](https://arxiv.org/pdf/cs/0212005#page=1), distinguish the relation allowing an environment from its restriction to combinators. They propose μa.∀b.(b→a). On [p. 15](https://arxiv.org/pdf/cs/0212005#page=15) they suggest an injection on **all** bound variables after Proposition 5.3. Conjecture 5.4 is the mutual-retraction statement. Conjecture 5.5 concerns reversal for a particular self-retraction. Proposition 5.6 gives an implication between these conjectures. The earlier Proposition 4.6 concerns simple types. A one-sided embedding decreasing the number of binders on the result path need not decrease the total number. In our example V has two binders and G(V) has three in total.

Here the maps are closed in term variables. Their type parameters may be free. At each fixed T the forward embedding of P(T) into T and the local mutual-retraction hypothesis are equivalent because [K and E](../formal/FrontierResearch/Split.lean) give the reverse direction. [Theorem 20](../output/pdf/one-test.pdf#page=27) excludes every isomorphism for those types. Hence the local implication in the combinator setting is equivalent to absence of the forward embedding. The paper does not assume that implication.

## Existing classification

- Kim B. Bruce and Giuseppe Longo, [Provable isomorphisms and domain equations in models of typed languages](https://doi.org/10.1145/22145.22175), STOC 1985, pp. 263–272. Checked the bibliographic entry against Crossref and [Bruce's publication list](https://cs.pomona.edu/~kim/Vita.html). Direct ACM PDF retrieval returned HTTP 403. Attribution of the mathematical result and its original numbering below comes from Di Cosmo.
- Roberto Di Cosmo, [Second order Isomorphic Types](https://www.dicosmo.org/Articles/SecondOrderIsos.pdf), author manuscript dated 1 September 1993. Definition 1.1, p. 2, uses both inverse equations. [Tables 1–2, pp. 5–6](https://www.dicosmo.org/Articles/SecondOrderIsos.pdf#page=5), assign pure explicitly typed λ₂βη to Bruce and Longo's Th². The pure rules are exchange of adjacent arrow arguments, exchange of adjacent universal binders, capture-free renaming and moving a universal past an arrow whose input omits that variable. All preserve both the total number of binders and the number on the result path, also under congruence. A change in a domain contributes zero to the latter count. [Definition 2.5 and Theorem 2.6, pp. 9–10](https://www.dicosmo.org/Articles/SecondOrderIsos.pdf#page=9), describe invertible terms by second-order finite hereditary permutations and cite Bruce and Longo, Lemma 2.4 and Theorem 2.5. In particular an unused binder cannot simply be erased. Theorem 20 formalizes one consequence independently. It does not formalize that classification.
- Joachim de Lataillade, [Second-order Type Isomorphisms through Game Semantics](https://arxiv.org/abs/0705.4226), arXiv v1, 29 May 2007, [published February 2008](https://doi.org/10.1016/j.apal.2007.10.008). [Figure 4 and Corollary 2, p. 54](https://arxiv.org/pdf/0705.4226#page=54), cover a calculus including products and a terminal type. Its equations allow distribution over products and collapse at the terminal type. The raw count proof for the pure language cannot be transferred to those rules. The final paragraph of §5, p. 55, proposes studying one-sided retractions as further work.

The [discovery log](README.md) records the broader search and its limits. This is a check of provenance and hypotheses. It implies no priority claim or complete survey of all later work.

## SHA-256 of inspected author copies

| PDF | Digest |
| --- | --- |
| Di Cosmo | `8dbe33c81ecaa7a820620e02f99eae829bde430d2d6e214ffedb967a48127849` |
| de Lataillade v1 | `de57a57c5d2655b25a0e7174b046ce1a3073bfe90c8865e5f49a73342605819e` |
