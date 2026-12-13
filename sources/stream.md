# Open case analysis for the natural-number shape

13 December 2026 · [issue 27](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/27) · source comparison and specialization

## Two earlier accounts

Martín Abadi, Luca Cardelli and Gordon Plotkin, [Types for the Scott numerals](https://lucacardelli.name/Papers/Notes/scott2.pdf), 18 February 1993, pp. 1-2. The first page gives the case scheme and a recursive type solving the Scott equation. The authors also consider a pure System F encoding. Use their notation G(X) = ∀R.R→(X→R)→R, M = ∀X.(G(X)→X)→X and N = G(M). In the second-page definitions a successor stores in(n), and the case branch uses f composed with out. Thus case on a successor gives f(out(in(n))). [Page 2](https://lucacardelli.name/Papers/Notes/scott2.pdf#page=2) explicitly distinguishes the isomorphism from βη cancellation in either direction. This construction supplies no open conversion of that expression to f n.

Christopher Jenkins, [Elaborating inductive definitions in Curry-style polymorphic type theory](https://cwjnkins.github.io/assets/Je20-Comp.pdf#page=13), comprehensive exam report, 14 May 2020, §4.1.2, printed pp. 12-13 (PDF pp. 13-14). The two displayed case reductions return the base argument or apply the branch to the original predecessor. The text discusses the uncertainty of such a solution in System F and gives a construction using recursive types. The paper here requires only conversion at one result type. It does not impose a cost model or infer a lower bound for execution time.

I checked both page images and the search results for combinations of Scott numerals, predecessor, open equations, System F and recursive types. The checked sources do not give a verified instance of the equal-position hypothesis. This is a limited discovery check. It establishes no priority.

| PDF | SHA-256 |
| --- | --- |
| Abadi, Cardelli and Plotkin | `b3be2aae2cdbcd41d2d50333f43d530c721ca76b812ca372a4151ec7c933e1f1` |
| Jenkins | `f473cf178f75574e88378508ac98241608ec9bb6cc4af7734323f12654529a11` |

## Why this question arises for Mendler's own rule

This is an ordinary specialization of the [1987 rules](mendler.md), independent of the interpretation of time costs in the later accounts. Take G above. Its occurrence of X lies in two arrow domains and so is positive. The 1987 formation rule allows this. Suppose its closed constructor C and recursor R at a closed type N preserve the displayed computation on open inputs, in particular at result E. For any result type E take a:E and f:N→E. Define

```text
z   = C (ΛA. λu:A. λv:N→A. u)
s n = C (ΛA. λu:A. λv:N→A. v n)
h = λa:E. λf:N→E. R[E] (ΛX. λj:X→N. λr:X→E. λp:G(X). p[E] a (λw:X. f (j w))) .
```

The step uses the map back to N, ignoring the recursive call. At z it selects a. At s n it returns f (id n), which reduces to f n on an open variable. This applies to E = P(O)→O with O = ∀X.X. Thus any implementation of this constructor and recursor preserving the open computation at G has to pass the case test. Alternatively, given a retraction for G with D(C b) =βη b on a variable, use h a f n = D n [E] a f. The [1999 formulation](icfp99.md) also gives this R rule. This local test leaves the full-language quantifiers open.

[Theorem 15](../research/claims/C021.md) starts with the case equations. Its Lean proof covers the implication from those equations to the retraction for P. The specialization from G above is an ordinary derivation. The theorem needs no conversion for arbitrary case data in the reverse direction.

## One stronger instance at G(N)

13 December 2026 · [issue 31](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/31) · [Theorem 19](../research/claims/C025.md)

The [formal proof](../formal/FrontierResearch/Scott/Rule.lean) uses the result G(N) itself. Given j:X→N, u:X→G(N) and p:G(X), the step returns ΛA.λa:A.λf:N→A.p[A] a (λw:X.f(j w)). At j = id the identity lifting cancels. This is the calculation of [Spławski and Urzyczyn, p. 5, Lemma 4(a)](icfp99.md) on a body with no inner fixed point. The expression here keeps the same carrier by using its map X→N directly. The derivation then uses the resulting decoder at E and N. It does not assume the reverse equation at G.

The last paragraph of [TLCA 21, p. 1](https://tlca.di.unito.it/opltlca/problem21.pdf) concerns the conjecture that two retractions imply existence of an isomorphism. The second construction takes any closed z:N as its default. The exported lemma chooses z = c b. Thus this projection depends on c through z and does not use d. The resulting successor and predecessor separately test [Régnier and Urzyczyn, Conjecture 5.5](https://arxiv.org/pdf/cs/0212005#page=15). Distinguish this from their Conjecture 5.4, which allows a term environment. See [source details](README.md). Neither conjecture is a theorem invoked by the Lean proof.
