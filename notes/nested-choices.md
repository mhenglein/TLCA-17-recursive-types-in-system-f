# Can the positive body force disjointness at every representation?

14 December 2026 · 17-ARBITRARY · A129 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7707986963) · base a5ab624c5f9a3660abe14370391ed2b1666288ae

## Route before implementation

Use [H from C100](../research/claims/C100.md) and the [policies of C124](choice-unions.md). Take the single positive body

    F(X) = ∀Y.(H(Y)→X→Y)→Y.

The X occurrence is under two arrow domains. A recursor satisfying the full law should split F(T) into T by instantiating its answer at F(T) and mapping the first map of the step over the X argument. This must be the actual open equation, with all typing and η conversions checked.

At F(T) take the C124 child with an extra skipped X argument. Its acceptance should still mean disjointness, independent of T. For a second layer at label 0 skip H(Y) and use a single X demand. Choose a handler **result token** with additional type slot 3, since that slot is invisible to the fixed predicate at 0. This should make the handler compare automatically on the C122 relation comparing only 0 while leaving the wanted two negations. Force a single token of T recognizing disjointness with all result path type demands restricted to 0. Use the same injection twice.

### Upper bound

For a fixed assignment to each free variable, allow a countable record of yes/no answers. If two pairs have the same record, truth on the first should imply truth on their union. Include in the record all the results of a previous test at all worlds and tokens when composing layers. For example if a family U has this property then H(U) should have it too. The side supplying the current choice of A can use the old U there. Equal records including the results ensure inclusion in U on the union from **both** sides. Also try readers, Church products, continuations and their arbitrary finite combinations.

For a carrier ∀Y.(D(Y)→Y)→Y suppose D is positive, agrees at the tips for each fixed Y and admits the preceding records for each such Y. Extend the intersection proof of C124 by recording the relevant records of D for each canonical least assignment. Only countably many such assignments are needed. The case of a nonempty fixed guard should use the record at the fixed predicate alone. This would give a necessary failure **at some fixed argument** of a smaller expression for each representation of this form. Test with an independent inner fold and both recovery controls. Do not infer that an arbitrary D is in the grammar.

### Falsification target

Let W(B)=∀A.(B→A)→A. At W(J), with J the C124 carrier, try putting an unrestricted root and a single clause whose premise checks the old child at J. That child is not subject to the label restriction. Check the stronger C122 condition on the raw demands, beyond the restriction on the result path. A behavioral simulation does not supply a program.
