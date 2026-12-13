# What the 1999 paper proves

13 December 2026 · [issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) · 17-A3

Zdzisław Spławski and Paweł Urzyczyn, [Type Fixpoints: Iteration vs. Recursion](https://doi.org/10.1145/317636.317789), ICFP 1999, pp. 102-113. All page pointers below use the [12-page copy](https://github.com/mietek/et-lang/blob/e43a5a8f8e4a242319d9dc3f3a62d19bbcb863cb/doc/pdf/splawski-1999.pdf) numbered 1-12. The key distinction is on p. 11. **Corollary 17 excludes λ2U using β alone. Conjecture 18 asks for its exclusion using βη.** Neither the stronger βη result nor the transfer of the negative β result to λ2R is proved there.

## What must a definition supply?

- **Pages 1-3, §§1, 2.** Start with Church-style System F. For each positive μX.τ give a polymorphic type T, a constructor from τ(T) to T and an eliminator of its prescribed type. The same operators must preserve the reductions for arbitrary arguments. The comparison with recursion on integers on p. 2 explains why a translation working only on closed data falls short. The second generic constructor display on p. 1 appears to misprint the codomain as τ. The earlier display, the abstract and §2.1 give the carrier.
- **Page 3, §2.** All free occurrences of X in τ must be positive. The [1987 rule](mendler.md) counts arrow domains modulo two. For P(X) = ∀B.B→X the count is zero, so X is strictly positive. For G(X) = ∀A.A→(X→A)→A it is two. This gives positivity only. Renaming avoids capture. The restriction on one lifting lemma below is separate from type formation.
- **Pages 3-4, §§2.1-2.4.** For the iterator I, the step at result B has type ∀X.(X→B)→τ(X)→B. For J the step has type τ(B)→B. Propositions 2 and 3 give β simulations for all arguments of the appropriate types. The proof for I has no map X→T. The authors associate I with Mendler 1991.
- **Pages 4-5, §2.5.** For R, attributed to Mendler 1987, the step has type ∀X.(X→T)→(X→B)→τ(X)→B. On `in p` the eliminator `R[B] g` computes `g[T] id_T (R[B] g) p`. The product-based Rec instead lifts the map taking each predecessor to itself paired with its recursive result. In λ2U (p. 2) Fold replaces the constructor. Unfold has type T→τ(T) and must undo Fold on any input. The reverse equation is absent.

The paper presents operator definitions and computations. I found no separate axiom list for all compositional translations, for example one requiring literal syntactic commutation with every substitution. Section 5 tests a fresh variable. It does not spell out an environment convention there. Page 1 calls the introduction a combinator. [Régnier and Urzyczyn, pp. 1-3](https://arxiv.org/pdf/cs/0212005#page=2) explicitly require an empty term environment for embeddings.

The [working interpretation](../research/problem.md) uses the usual extension of the identity on System F, with binding, typing and substitution respected. It supplies term-closed operators, and a closed type for a closed source type. The negative tests use only their indicated open **conversions**. A simulation by reductions implies these conversions. No converse, parametric equation, observation principle or normalization claim is needed. For P the carrier may even have free type parameters. See [C002](../research/claims/C002.md) and the [separate G calculation](stream.md). Neither calculation assumes the general translation theorem below.

## Why the translations do not prove the β result for R

**Page 5, Lemma 4 and Proposition 5.** The two directions can change the fixed-point body. Write τ′ for the recursively translated body. Use fresh variables throughout.

1. To implement U in R, use the R fixed point T of X ↦ ∀Y.(X→Y)→τ′(Y). Fold introduces a function that maps its input along the supplied X→Y at X = T. Unfold uses R with a step that ignores the recursive call and applies this function at T to the map back to T. After the computation, the lifting of the identity on τ′ must cancel. Lemma 4 uses βη. It assumes the bound variable has no free occurrence inside another μ in the body. The translation arranges this by moving dependence on X outside τ′ with the fresh Y.
2. To implement R in U, use the U fixed point T of X ↦ ∀B.(∀Y.(Y→X)→(Y→B)→τ′(Y)→B)→B. Unfold the value, instantiate at B and supply the step. The constructor folds a function that gives the step the type T, the identity, this elimination function at the chosen arguments and the original input. Substitution gives the stated R computation.

Proposition 6 on pp. 5-6 treats Rec and U. The text credits Spławski's thesis and related results of Geuvers and Matthes. A mutual interpretation of systems gives no identification of their carriers at a fixed body. At P one can instead use the same carrier and a direct step. Term η removes the argument b from `λb.x[B] b`. Type η then removes B from `ΛB.x[B]`.

**Page 11, §§5-6.** The β embedding test is `G(F x) =β x` for fresh x. Theorem 16 bounds the depth of the input type by the depth of the intermediate type. Corollary 17 applies it to λ2U, discussing X free in τ and τ different from X. For P the arrow increases depth. The later [depth convention on p. 3](https://arxiv.org/pdf/cs/0212005#page=3) ignores ∀, so that comparison alone gives no strict increase for τ = ∀Y.X. Only the system-level statement and the P instance matter here.

Section 6 asks separately whether U can be interpreted in R or Rec by β alone, and whether U can be interpreted in System F by βη. The authors point out that the depth bound fails with η. They propose tracking several paths. The short β summary in [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) should be read alongside these distinctions. The question about full βη definability remains unresolved in this investigation.

## Which text was checked?

- Paweł Urzyczyn, [Edinburgh lecture notes](https://github.com/mietek/et-lang/blob/e43a5a8f8e4a242319d9dc3f3a62d19bbcb863cb/doc/pdf/urzyczyn-1999.pdf), 13 April 1999, p. 1 and §§7-10, pp. 7-9. The earlier Proposition 3 uses the same carrier for U in R. Theorem 4 uses length. Compare [the 21 June announcement](https://www.engineering.upenn.edu/~sweirich/types/archive/1999-2003/msg00164.html) and [the 30 June pointer to the notes](https://www.engineering.upenn.edu/~sweirich/types/archive/1999-2003/msg00172.html) with the new carrier in Proposition 5 and the depth theorem above. The acknowledgements on p. 11 thank Matthes for finding a gap and Lee for a late correction. They do not identify a particular line. I rely on the full text for theorem scope.
- [The ICFP program](https://web.archive.org/web/19991103143049/http://www.cs.cmu.edu:80/~petel/icfp99/conference-program.html) lists the talk on 27 September 1999. [The author's publication list](https://web.archive.org/web/20000609124056/http://zls.mimuw.edu.pl:80/~urzy/ftp.html) points to `icfp2.ps.gz` and `edynburg.ps.gz`. The ACM PDF request returned 403. I could not retrieve icfp2 from the original server. The copies checked here have matching titles, authors and DVI names. The [bibliography history](https://github.com/mietek/et-lang/commit/6a60b843443d110b175d5cd9c8bf98878efb0344) records both paths on 23 July 2015. The links above pin a 2019 revision. These are repository dates. No claim of exact identity to ACM's files is made.
- Page 3 credits [26] for much of §2 and [28] for the earlier report of Corollary 17. Page 12 identifies these as Spławski's 1993 Wrocław thesis and Urzyczyn's Warsaw report TR 99-01 (256). These two references have not been independently checked here. See also the [citation search and limits](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1#issuecomment-7666953467). No new priority claim.

| File identified by PDF title | SHA-256 |
| --- | --- |
| ./icfp2.dvi | `4d0fc2352da1080f88faf08cc4ef8e785c984440c499b789771442541eef515a` |
| edynburg.dvi | `992cec133a367a8b547f0eb7e1b72e384717f8e92fe146e0329701df86f4c7cd` |
