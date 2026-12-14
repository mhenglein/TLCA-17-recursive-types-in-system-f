# Double negation with a free answer atom

14 December 2026 · 17-RIGID · [issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106) · base 4b208dd1e6cd7df44d86dfddaa17401937cf410a

## Route before implementation

Hold A free and put F(X) = (X → A) → A. The [source rule](../sources/icfp99.md) at carrier T(A) would give a retraction. Take the step at answer F(T) sending X, j, r, p to λk. p (λx. k (j x)). At X = T and j = id, term βη gives back the open p. Two arrow domains make X positive. There are no nested fixed points in this test.

Ask whether any finite T(A) admits this retraction. In the structural graph model, let A range over all candidates at a fixed tag and let J denote membership in T(A). Write e for the hypothetical encoder. The open equation and typing would imply, on all closed graphs p,

    J(e p) iff every closed k with A(k x) for every closed x in J gives A(p k).

Use A to distinguish exact continuation graphs. A constant p can test A(z). Reject a marked pair of z and k exactly when k is constant z, to test the complement of A(z). In other disjoint records try to encode the following operation for any preassigned relation R.

    J(e (probe z)) iff for every closed y there is a closed x in J with R(z,y,x).

Use this to combine tests by conjunction, disjunction and quantification over closed graphs. Try to compile the test and its negation through arrows. The programs performing the tests must be graph operations with finite positive support, even when the external predicate is arbitrary.

For a type with A of only one sign, one of its membership predicate and its complement is monotone in A. Reserve another set of records in A for the monotone directions of all these predicates, selecting A by a simultaneous least fixed point. Try to derive a contradiction by feeding a graph reducing the complement of J to J into its own argument. Check the boundary at quantifiers with mixed signs, the fixed-tag assumption, and a positive control with the interpreter of the body held fixed at just one answer.
