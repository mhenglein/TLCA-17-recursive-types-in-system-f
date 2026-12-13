# Review of the logical test and composition example

13 December 2026 · [issue 13](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/13) · [proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c56e8e8cbab891c08a4b9ab4229f17b53feef64f)

The paper reader reconstructed a closed inhabitant of the function carrier and verified that the recursor, rather than a one-sided retraction alone, gives the contradiction. Section 9 now displays this inhabitant. The reader also reconstructed the [composition control](chain.md) and asked for a sharper distinction from Theorem 6. The text now states explicitly that words there end at A, whereas the counterexample returns A → A.

The separate formal reader checked `means`, insertion under binders, weakening, substitution and the two quantifier rules. The reader verified that the R step uses the implication P(X) → X and the recursive premise X → false, and that the type in `functionTrue` is the closed carrier in question. No quantifier flaw was reported.

This is a necessary condition on the explicit Mendler recursor in an empty term context. It does not show that all retractions at that carrier are impossible. The model counterexample does not assume any program can inspect private tags.
