# An input that supplies a family of answers

13 December 2026 · [issue 39](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/39) · [Theorems 28 and 29](../output/pdf/one-test.pdf#page=42)

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks for recursion in Mendler's sense. The open law and types in [Section 42](../output/pdf/one-test.pdf#page=36) use [Mendler 1987, pp. 26–28, Figure 3.1](mendler.md) and [Spławski and Urzyczyn 1999, §2.5, pp. 4–5 of the checked copy](icfp99.md). Compare the iterator of their Proposition 3. No restriction on System F type applications is part of the input to the exclusion. The conclusion concerning an unsafe type application is about any proposed programs.

In [Régnier and Urzyczyn, p. 3](https://arxiv.org/pdf/cs/0212005#page=3), P(A) = ∀Z.Z→A occurs as the proposed body of a fixed point. In Theorem 29 it plays a different role. The source body used to check that the program types have inhabitants is just X. The candidate carrier takes a family P(B) as an argument inside another universal. That change allows one typed program to forward different responses at arbitrarily many requested types. The counterexample only concerns the test.

For the specific mixed carrier of Theorem 28, [Theorem 2](../research/claims/C008.md) already rules out a one-sided retraction for the particular body P. That earlier premise cannot decide the identity body, whose identity embedding works at every type. Theorem 28 uses the recursive call and the map back. Both are available in the same computation, including when the source body is X. Neither result requires uniqueness or an inverse equation.

## Related negative result with the identity operator

Christopher Jenkins, Aaron Stump and Larry Diehl, [Efficient lambda encodings for Mendler-style coinductive types in Cedille](https://arxiv.org/abs/2005.00199), EPTCS 317 (2020), 72–97. [Page 82, §3 and §3.1](https://arxiv.org/pdf/2005.00199#page=11) shows a corecursive computation using cast erasure in CDLE and a pointwise equation for destructing a constructed value. The signature requires monotonicity for casts. [Page 83, Figure 7](https://arxiv.org/pdf/2005.00199#page=12) refutes the reverse equation for their encoding using the identity signature. This concerns greatest fixed points and a particular encoding. The rule tested here concerns a least fixed point and does not ask for that reverse equation.

Checked the publisher-formatted arXiv v1 of 1 May 2020 by indexed text. No local file or digest. Searched again on 13 December 2026 for Urzyczyn, Spławski, Mendler, System F definability, βη, polymorphic retractions, TLCA 17 and repositories. [OpenTCS](https://opentcs.cc/problems/recursive-types-in-system-f/) explicitly reports a historical status only. No settlement found through these searches. See the [bibliography](README.md) for other searches and coverage limits. No priority claim.
