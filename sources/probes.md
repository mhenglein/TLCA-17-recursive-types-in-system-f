# Which part of iteration remains after changing both programs?

13 December 2026 · [issue 38](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/38) · [Theorems 26 and 27](../output/pdf/one-test.pdf#page=46)

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) distinguishes the 1991 induction result from the 1987 recursion question. Use the least fixed point and the open R equation from [Mendler, §3.1.1, pp. 26–28](mendler.md). The identity body X meets the positivity condition, as does P(X) = ∀B.B→X. The tests here only need finite System F expressions. They impose no bound on impredicative instantiation.

[Spławski and Urzyczyn, 1999, §2.4, Proposition 3](icfp99.md) use the type ∀D.(∀X.(X→D)→E(X)→D)→D for iteration. Theorem 26 takes just this type for E(X)=X and E(X)=P(X) as examples. Neither program is fixed. For each of these carriers it excludes the full §2.5 rule at every body F, which need not be E. Corollary 17 concerns the β-only test for Unfold and Fold. The proof of Theorem 26 works with both η rules. It neither extends Corollary 17 to βη at all types nor assumes its transfer to R.

- [Theorem 14](../research/claims/C020.md) already excludes decoding P on these two carriers. Its target is a one-sided embedding for P. Theorem 26 concerns a different premise. In particular the identity type operation admits an identity embedding at every carrier.
- [Theorem 23](hidden.md) fixes the actual iterator constructor, or forces it using a particular iterator equation. Here the constructor is free to change even on the iterator carrier.
- Andreas Abel, [A Polymorphic Lambda-Calculus with Sized Higher-Order Types](https://www2.tcs.ifi.lmu.de/~abel/diss.pdf#page=89), 19 June 2006, §4.4, pp. 89–91. Page 89 describes the βη negative statement as conjectural. Page 90 gives the MRec type and interprets X as an approximation. A recursive step can embed an element of X into the carrier. That map is absent in iteration. Abel's direct simulation uses sized types, a fixed point and a destructor. The comparison helps identify the operation being tested. Those extra constructs are unavailable in pure System F.

Theorem 27 uses an additional argument ∀B.B→X→B in the proposed carrier. This argument was chosen to test the proof, and is not required by the source rule. It lets the constructor supply an observer at every B. The handler detecting those observations is a semantic value. There is no reason to suppose System F can implement that handler.

Checked the indexed PDF text of Abel's thesis and searched for System F retractions, iteration, primitive recursion, destructors and Mendler encodings on 13 December 2026. The direct PDF host did not resolve locally, so there is no local digest for this source. See the [earlier comparison](hidden.md) and [bibliography and coverage limits](README.md). No full solution found in this check. No priority claim.
