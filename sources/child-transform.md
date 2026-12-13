# Calls at a fixed carrier and the use of normal forms

13 December 2026 · [issue 50](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/50) · [C042](../research/claims/C042.md)

The step and specialization at the positive option operator follow the [source comparison for Section 22](stream.md), [Mendler 1987, Figure 3.1](mendler.md) and [Spławski and Urzyczyn 1999, §2.5](icfp99.md). The [word carrier](packages.md), handler builder and changed call are proposed System F programs. A general compositional translation has no obligation to choose this particular form. The original question is [TLCA 17](https://tlca.di.unito.it/opltlca/problem17.pdf).

## Normal forms

I checked these sources on 13 December 2026.

- Arthur Freitas Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz, [Strong Normalization for Church-Style System F](https://isa-afp.org/entries/System_F_Normalization.html), Archive of Formal Proofs, 2 September 2026. [Theorem strong_normalization](https://isa-afp.org/browser_info/current/AFP/System_F_Normalization/System_F_Normalization.html) has premise typing k Γ M A and conclusion SN M. It includes open typed terms, term and type β under all contexts. The [subject reduction theory](https://isa-afp.org/browser_info/current/AFP/System_F_Normalization/System_F_Subject_Reduction.html) uses the corresponding substitutions. The web preview failed on the first theory. Both HTML files returned HTTP 200 directly. I read the declarations. I did not replay Isabelle. The working note links to a [course](https://pauillac.inria.fr/~remy/mpri/cours-sf.pdf) where a search also reaches different normalization judgments. The paper uses the precise System F result above.
- Peter Selinger, [Lecture Notes on the Lambda Calculus](https://courses.grainger.illinois.edu/cs522/sp2016/LectureNotesOnTheLambdaCalculus.pdf#page=28), arXiv:0804.3434v2, 26 December 2013. Section 4.2, p. 28, states untyped confluence for β and βη. Section 4.4, ending on p. 36, proves the βη case. This is the metatheorem used after coding both term and type applications.

Neither reference asserts reflection for the raw annotated conversion used in the repository. Section 87 proves the needed comparison at two typed endpoints. The common type fixes the two binders and the kind of each successive neutral application. This is an ordinary argument. The formal [head tests](../formal/FrontierResearch/ChildTransform/Head.lean) and [case obstruction](../formal/FrontierResearch/ChildTransform/Point.lean) use semantic soundness directly. The two-program experiment is independent of the proofs. See the [search limits](README.md). No priority claim.
