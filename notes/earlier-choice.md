# Can any fixed map preserve the child?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712073102) · Base e61275b61f9d8abf6fb65f89eb80097aa3014624. See [the approved question](../research/problem.md), [C100](../research/claims/C100.md), [C117](../research/claims/C117.md), [C124](../research/claims/C124.md) and [the earlier example](child-requests.md).

## Route before implementation

Take H from C100, the Mendler iterator M, the Church iterator J and

    N(S) = ∀Y.(∀X.(X→S)→H(X)→Y)→Y
    r : N(S)→S
    e p = ΛY.λh.h[N(S)] r p

Keep r completely arbitrary, closed and typed. Assume the H split at e. On a test of a single child t, C117 requires at least one trace at an output q of the shape in ChildRequests. Every request for r in q with argument bag supported on t has a return at S. If all these returns pass then we should be able to take X containing t, and force q to pass. Seek a single trace obstruction for all r and d. The stronger question is whether any encoder at this carrier can work.

1. Add one world strictly before the star of C124. Allow every persistent predicate with empty labels. At label 1 initially allow only the predicate false here and true from the star onward. At label 2 initially allow only the total predicate. They are both available at the star in every policy of C124. Use only these three initial options. At the star use C124 unchanged. Prove soundness including every compound type substitution, via a pair of a present test and the old star interpretation.
2. At S find a token z testing disjointness at the star root. At M try label 1 for A, one handler with empty X label demand and pass from X to A only at d. Give the handler the H(X) observation from C124. At N(S) ask for 1, and one handler choosing X at 2. Request z from the map on a selected d distinct from y. Ignore the payload. At the star a predicate at 2 accepting only y avoids d so this token should pass for every policy. At the earlier world X must be total. A false early Y requires z to pass there, including at the star. To make early and star acceptance of z agree, choose the observation's first label and its inner guards carefully. Try the H layer with empty labels to read this child exactly.
3. Study the restricted recovery this would force through S. A token passing at the star must still pass at the earlier world on the union of two policy pairs that agree on a countable record. At the constructor output select the finite list of projections supporting the child. Check the condition at later worlds independently. If the same list works for all complementary partitions, use the diagonal of C124.
4. For S = M, each step is a positive closure rule on Y. Its premise involves a choice of X, map tests from X into Y and H(X). For fixed X try to prove the union condition for H(X), including the early world. Retain a witness X for each successful premise in the record. Such predicates have countably many bits. At a world and each subset of the finitely many step returns, intersect persistent Y satisfying closure strictly later and containing the selected returns there. Retain this least assignment and witnesses. Work backwards from the tips. Try to show the least assignment is below any assignment closed on the union with those returns. Test the unrestricted Y case separately from the fixed labels.
5. Check where the argument stops if r is allowed to depend on other data, or if the carrier itself changes. Review semantics independently. Run Lean with declaration audits, clean kernel replay, combined imports, repository checks and clean reproduction. Push only on the claimed personal branches and link to verified work in the issues.
