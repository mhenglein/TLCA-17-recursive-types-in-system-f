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

## Extending the test under a quantifier

The first proof at 3a4d044 stops when A has both signs under an outer universal. Test a stronger statement. No first-order formula over closed graphs with arbitrary atomic predicates monotone in A may define the whole family J(A,x), uniformly for all A. Use pairing to treat any number of graph arguments as one. Encode finitely many monotone atoms in a single table. Use implication and universal graph quantification as the logical basis, with arbitrary A-independent predicates among the atoms.

This would allow an arbitrary family of candidate predicates indexed by closed graphs to witness all the failures at a binder. It must work uniformly before choosing A. In particular test the bottom-only candidate for a covariant bound variable. When all its immediate input types are covariant on the result path, try all complements of single nonbottom graphs plus total. Do not assume this covers the mixed cases. Seek an explicit family where every fixed set of this size misses some A.

## Witnessing a failure with a choice depending on the argument

At ∀X.(A → X) → (X → A) → A one can pin an arbitrary candidate for X by the two maps. A fixed graph-indexed family cannot cover every assignment. Test whether, after seeing the first argument f, it suffices to take just bottom and the values of f on A. This would remove the binder from the first-order test. Try both directions in general, taking the smallest admissible X at (U → X) → V(X) for increasing V, or the largest at (X → U) → V(X) for decreasing V. In the latter case remember to test g(bottom) separately. Allow U and V to nest previous eliminations.
