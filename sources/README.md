# Sources and limits

**16 December 2026.** The [direct comparison with Mendler's printed p. 31](mendler.md#the-printed-rule-at-lics-1987) confirms the positive body, the two maps given to the step and the exact computation used in the proof.

**15 December 2026.** The [source comparison for the direct result](word-transfer.md) identifies the positive body, precise translation requirement and limits of the [paper](../output/pdf/word-transfer.pdf). The [reader and mutual-retraction questions](retractions.md) have a different scope. The following earlier inventory records the historical search and access limits.

Checked 13 December 2026. No paper is redistributed. The SHA-256 values below identify the downloaded PDFs. Web-indexed text and abstract-only records have no local digest.

## Question and proposed obstruction

- Paweł Urzyczyn, [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf), p. 1, submitted 1999, PDF updated 4 February 2014. The historical [anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html) distinguishes the inductive result attributed to Geuvers and Spławski from Mendler 1987. The [OpenTCS entry](https://opentcs.cc/problems/recursive-types-in-system-f/) explicitly carries forward a 2014 status.
- Urzyczyn, [Problem 21](https://tlca.di.unito.it/opltlca/problem21.pdf), p. 1, submitted 2007. The final paragraph suggests the mutual-retraction route. The matching problem is separate.
- Laurent Régnier and Paweł Urzyczyn, [Retractions of Types with Many Atoms](https://arxiv.org/abs/cs/0212005), IML report attributed to 2001 by TLCA, corrected September 2002, arXiv v1 on 5 December 2002. [Pages 1–3](https://arxiv.org/pdf/cs/0212005#page=3) distinguish arbitrary term environments from combinators. Their ≤ requires combinators in an empty term context. Conjecture 1.1 concerns embeddings. Their example of a prospective obstruction is μa.∀b.(b → a). Page 3 also reports the earlier β depth bound for b → T.
- [Pages 13–15](https://arxiv.org/pdf/cs/0212005#page=13), Example 5.1 invalidates a simple rank argument. Proposition 5.3 sketches free-variable inclusion, which says nothing for closed types. Conjecture 5.4 concerns mutual retractions with environments. Conjecture 5.5 asks whether each self-retraction reverses. Proposition 5.6 gives a conditional implication. Proposition 4.6 is about simple types.
- [Type isomorphisms](isomorphism.md) records the pure System F classification of Bruce and Longo as presented by Di Cosmo, the version with products, and the precise restriction of the mutual-retraction question used in Theorem 20.
- [Bound-variable counts](packing.md) distinguishes the unnumbered suggestion after Proposition 5.3 from the two conjectures about mutual and self-retractions. A specialization of Example 5.1 already gives a count failure.

## Recursive and iterative presentations

- [Negative choices](negchoices.md) distinguishes the three polarity tests.
- [Two-input selector](selector-unions.md) compares increasing and arbitrary unions and credits Pitts.
- [Closed components](components.md) compares the invariant predicate proof with Pitts’s method.
- [Case analysis with an abstract child](packages.md) distinguishes the word reader tests from the source rule.
- [The mixed test](arrays.md) separates the finite alphabets in the model from the unrestricted instances in the equation.
- [Functions of arbitrary simple order](growth.md) identifies the source rule, the use of later stages and the quantified boundary.
- [Functions of the answer](rows.md) separates Theorem 31’s restriction on the carrier from the source operators and records further searches.
- [Four type tags](finite.md) links Theorem 30 to the open law and distinguishes Peng’s TLCA 5 separation of typings for unchanged terms.
- [Families of answers](joins.md) distinguishes Theorems 28 and 29 from the P retraction and a separate negative result on coinduction.
- [Changing both programs](probes.md) compares Theorems 26 and 27 with iteration and earlier fixed-constructor tests.
- [Exact type arguments](diagonal.md) compares the premise of Theorem 25 with the open recursion rule and with results on casts.
- [Existence and uniqueness](interaction.md) distinguishes Theorem 24 from induction and initiality and checks the assumptions on primitive recursion.
- [The iterator and the hidden type](hidden.md) identifies the representation in Proposition 3 and compares Theorem 23 with typed destruction in Cedille.
- [Finite layers and pairing](tower.md) compares the categorical pairing method and earlier iteration encodings with the open equations in Theorem 22.
- Paul Francis Mendler, [Inductive Definition in Type Theory](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=40), Cornell thesis 87-870, September 1987. The [direct reading](mendler.md) of §3.1.1, reductions 1-6 and Figure 3.1, pp. 26-28, confirms the positivity condition and both computations.
- Nax P. Mendler, [Recursive Types and Type Constraints in Second-Order Lambda Calculus](https://lics.siglog.org/1987/Mendler-RecursiveTypesandTy.html), LICS 1987, pp. 30–36. [Printed pp. 30–31](https://archive.org/details/logicincomputers0000unse_n4m6/page/30/mode/2up), §2.1, Figure 1 and reductions 1–5 give the formation, typing and computation rules for the least fixed point. [Access and scope](mendler.md#the-printed-rule-at-lics-1987).
- Zdzisław Spławski and Paweł Urzyczyn, [Type Fixpoints: Iteration vs. Recursion](https://doi.org/10.1145/317636.317789), ICFP 1999, pp. 102–113. The [direct source check](icfp99.md) recovers Propositions 2-6, Theorem 16, Corollary 17 and Conjecture 18 from a public copy. The β-only theorem is about λ2U. The interdefinitions with λ2R and λ2Rec use βη. Earlier notes, the working problem page and reviews predate this recovery.
- Spławski, [Defining Recursors by Solving Equations in Second-Order Lambda Calculus](https://citeseerx.ist.psu.edu/document?doi=4d985d2307fb953ccfdae0bc925608d0ebea4b7f&repid=rep1&type=pdf#page=7), Schedae Informaticae 12 (2003), web-indexed text. Abstract and §§2.1–2.2, pp. 50–51, give Church-style syntax, positivity, the lifting through ∀, and the distinction between iteration and recursion. An iterator receives the recursively computed result. Rec also supplies the predecessor. Section 3, p. 52, invokes parametricity or uniqueness with a pair equation. Section 4, p. 53, attributes mutual βη interpretations of λ₂R, λ₂Rec and λ₂U to the earlier work. It gives Unfold after Fold and distinguishes β impossibility from a βη conjecture.

## Discovery log

Queries included “polymorphic retractions”, the exact titles, “Mendler” with “System F” and “recursive types”, the TLCA number, and domain searches of arXiv, Hexagon and GitHub. GitHub repository searches for “TLCA recursive types”, “system f mendler”, “polymorphic retractions” and “retractions lambda calculus” returned no matches. This does not search all source code. A separate citation search reported 23 OpenAlex citations for the 1999 paper and sampled later work. An attempted repeat hit a rate limit. Neither count nor coverage is a priority guarantee.

A [follow-up across the two records](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1#issuecomment-7666953467) returned 15 and 22 citing works, 34 distinct OpenAlex IDs. Each parent count was one higher. This was a title screen with selected full-text checks.

Related work includes [Abel and Matthes, CSL 2004](https://www.cse.chalmers.se/~abela/csl04final.pdf) on higher-order constructors and [Jenkins and Stump, 2021](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/49B54AE2D6EAEC542726B65DA7CFC140/S0960129521000402a.pdf) on Cedille. A different target calculus cannot alone supply System F βη conversion. No checked hit supplied a complete answer. Repeat discovery before any claim of novelty.

## PDF fingerprints

| Input | SHA-256 |
| --- | --- |
| Cornell thesis 87-870 | `c0ec9e1d8caa8bbe101dee706bfd51c7d6210e6f760346ab9c6cdb43bfda68ca` |
| Problem 17 | `96530a4272d0daf1519ca8ea79b06d9b53d50d43de414c6892f93c4306c19e42` |
| Problem 21 | `27b823021ea589b60280306db182ff62b6bfb560829be4825c6c56934edcd638` |
| cs/0212005 | `bb9e0ff09b970791502f5a258684775ff3c8437179cca6e04a946001cd4ed745` |

## Direct bridge for the selected operator

[Geuvers, July 1992, Definition 5.3](geuvers.md) gives the constructor, the step with two function arguments, and the reduction attributed to Mendler 1987. The checked implication uses this rule directly. The categorical Rec presentation in Spławski 2003 uses a product and is distinct from that R syntax.

## Repository recheck

On 13 December 2026, GitHub README searches returned this project alone for “TLCA 17”, zero hits for “polymorphic retractions” and three for Mendler with “System F”. The other two were [a bibliography](https://github.com/dpndnt/library) and [a collection with separate Agda and Cedille work](https://github.com/ionathanch/scraps). Neither README announced a solution. These queries had fewer than the ten-result limit. A second search of indexed preprint and theorem-proving pages for Mendler, polymorphic retractions, System F and TLCA 17 did not identify a verified full resolution. Index coverage and posting dates may lag.

## Mixed components and changed calls

[Two selectors](mixed-selectors.md) compares Theorem 38 with the source rule and earlier predicate construction. [Changed calls](child-transform.md) covers the ordinary proof of Theorem 39, including β normalization in explicit System F and untyped βη confluence.

[Finite selector families](finite-selectors.md) records how the full rule is tested for every arity in Theorem 40. [Two open cases](direct.md) gives the source specialization and normalization assumptions of Theorem 41.
