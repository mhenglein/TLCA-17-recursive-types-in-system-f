# Functions of the answer and the scope of the test

13 December 2026 · [issue 42](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/42) · [Theorem 31](../output/pdf/one-test.pdf#page=56)

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about **recursive** types. The construction for inductive types is a distinct result. [Mendler, Cornell thesis 87-870, Figure 3.1](mendler.md) and [Spławski and Urzyczyn 1999, §2.5, pp. 4–5](icfp99.md) give the two maps in the step, one back to the carrier and one for recursion. See [the precise judgment](diagonal.md). The question concerns a compositional definition on every allowed type operator and an equation on open inputs. We test only a necessary consequence, with an arbitrary step and a fresh result variable. We allow both β and both η equations. No principle comparing programs on closed arguments is used.

The type B that determines the list of functions in [C035](../research/claims/C035.md) is **inside a proposed System F carrier**. The grammar there is our restriction on the carrier. It imposes no restriction on the source formation rule. Even at the positive body X and with both program types inhabited, a proof against these carriers leaves the choice of a different finite representation open. A semantic counterexample to our test supplies no System F terms.

The closing paragraph of [Problem 21](https://tlca.di.unito.it/opltlca/problem21.pdf) and [Régnier and Urzyczyn, corrected 2002 report, pp. 2–3 and 14–15](https://arxiv.org/pdf/cs/0212005#page=3) motivate a retraction criterion. [C026](../research/claims/C026.md) separates the isomorphism test. [C027](../research/claims/C027.md) and [C028](../research/claims/C028.md) record limits of numerical bounds. No implication from mutual polymorphic retractions to isomorphism is needed for Theorem 31.

## Additional discovery check

On 13 December 2026 I checked the two problem entries and the report again and searched by problem number and title, Spławski, Urzyczyn, Mendler, βη, type fixpoints, System F, retractions, GitHub and arXiv. The [OpenTCS entry](https://opentcs.cc/problems/recursive-types-in-system-f/) warns that it uses a 2014 status. It does not verify present priority.

Three GitHub README searches returned complete API responses. The counts are snapshots of indexed READMEs, with no implication about unindexed work.

- “TLCA” with “recursive types” returned six repositories. The additional hit since [the previous check](finite.md) was [an account of TLCA 5 at 85c491d](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/85c491dd891ff87f93a9b8f4d5cd02b80efaa638/README.md). It states a separation for the typing of a pure term in positive recursive types and Curry-style System Fω. As with [Peng’s separation](finite.md), inserting constructor and eliminator programs can change that term.
- “Mendler”, “System F” and “recursive types” returned this project and [a bibliography at 7909c6c](https://github.com/dpndnt/library/blob/7909c6c9e47e1e93709282ea1b8005370f3aa7cc/README.md). The Mendler thesis listed there is on inductive definition.
- “polymorphic”, “retractions” and “System F” returned [one repository at 5474f4f](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/README.md). I found no announcement of a solution to this specific open equation in its README.

I found no full resolution in these checks. They do not establish priority or the absence of a solution.
