# Independent readings of the closed callback proof

13 December 2026 · [issue 9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/9) · [proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4c54d4601ba2dab619b6cc8abc03f0453b3f4224)

The paper reader read the original question and paper without Lean. The reader found the revised Section 6 resolved the main objection in [the earlier review](four.md), then reconstructed the fixed-answer test and the three-spike argument. The reader wanted explicit reduced sets of pairs, both choices retained at 3, a clear distinction between inner and outer binders, the bottom-row induction and the full callback. The revised Section 7 states these points. The reviewer's final shorthand for T accidentally omitted the last arrow. The displayed theorem and the formal reader both use ∀A. ((P(A) → A) → A).

The formal reviewer checked the policy, substitution and instantiation, the body equivalence, the extra case and the original four-input test. No proof flaw was found. The choice of codes is a particular model. Nothing requires source type instances to be syntactically restricted.

The reviewer flagged the lack of a rule converting types in `Has`. In the explicit System F fragment used here types contain only variables, arrows and universal binders. Bound names are indices, and there is no type-level application or computation. The βη rules are on terms, including type abstraction and instantiation. A proof using a different source convention would require a bridge. The raw target conversion is conservative for this negative conclusion because each well-typed generating equation is also a raw equation. The exact primary translation clauses remain subject to [the existing source limitation](../sources/README.md).

The local theorem composes with [C002](../research/claims/C002.md). This review did not establish a solution for arbitrary T.
