# Finite rows with independently chosen pairs

13 December 2026 · 17-U · [issue 21](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/21) · proof outline · starting point e939436

## Question and possible obstruction

In C015 and C016 the test applies to a supplied type argument U. Instead suppose the value receiving U has type ∀B. B → B. Is any restriction on U needed here? If a pair of functions passes at the minimal relation M with one arbitrary pair (x,y) added, then the corresponding outputs belong to M or are exactly (x,y). This suffices for every relation containing M. The catch is that there are infinitely many choices of (x,y). Showing separately that each has finitely many rows would not justify the universal step.

## Target

Keep arbitrary finite T and the same open equations. Call an application f[U] safe for this attempt if one of the following holds in its own typing context.

1. U is a variable.
2. U is fixed under local type abstractions. Its internal quantifiers meet the receiver condition below.
3. The receiving type ∀B.V of f meets the condition on its outer binder. U can be any well-scoped System F type, including one built from local variables.

Condition on B. Either all occurrences are negative, or follow the spine of V. At an arrow the domain must be B itself or contain only negative occurrences of B, including none. At an intervening universal keep going, with the name of B kept fresh. The final variable imposes no condition. Thus positive-only bodies qualify, as do B → B and B → B → B. The Church numeral body (B → B) → B → B fails. Count one for each direct B argument. Use any common finite bound m over the selected applications and the relevant binders of fixed arguments.

## Proof route

1. Use the four tags, constant H, bottom, M and total as in C015. At each tag include every relation consisting of M and at most m additional pairs. Also allow any fixed finite list of relations with finitely many rows containing M.
2. Prove a stronger row result by structural induction. Let a type assignment depend on parameters p and q chosen independently. Each variable's relation on (p,x) and (q,y) must have finitely many rows. Prove this for every type. This is equivalent to a finite union of sets of the form A × B. At an arrow first include the two argument inputs among the independent parameters, use implication on finite rows, then quantify over both arguments. For a universal, consider separately each tag and each fixed entry. For the new tests extend p by the left entries and q by the right entries of the extra pairs, using equal fixed lengths and independent choices. Membership depends on which positions equal x on the left and y on the right. Quantify these parameters independently. No simultaneous equality between a left and a right parameter is permitted. Finitely many lengths suffice.
3. To test the receiving binder at an arbitrary relation Q containing M, shrink Q along a failed test on its body. At each direct B input retain the one actual pair. Every domain negative in B still accepts the chosen arguments after shrinking. Record the same tag and relation at each intervening binder. Failure at the final variable persists. Thus checking the small tests suffices. For a negative-only body use total. An equivalent positive proof threads a partial list of required pairs through the spine.
4. Induct on each fixed argument to compare policies with and without additional entries. Apply the preceding result separately at each supported binder. Thus each fixed argument can supply a new entry with finitely many rows and keep its meaning. Use weakening from C015 and the existing substitution lemma. Type applications of kind 3 use the receiver result directly. There is no assumption that Q is itself available at a tag.
5. Apply the contradiction from C015 and C016. The semantic step still receives an actual entry at the final variable. Check that no use of finiteness of the set of all entries remains, as opposed to finiteness of the rows of T.

## Falsification

Check the control that previously changed the identity test. Require a real typed application with an argument mentioning a surrounding type abstraction. Test a binder under another universal and a contravariant domain. For the Church type, a related pair of functions must preserve the chosen subrelation, so the orbit of one element might already require more than m pairs. Distinguish failure of the route from a possible embedding. The goal still permits completely unrestricted type applications.
