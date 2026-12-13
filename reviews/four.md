# Review of the four-input proof

13 December 2026 · [issue 8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/8) · proof [473aa83](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/473aa831f3436a0fd3cd17b0264cca4ecb589633)

The paper reader independently reconstructed the five profiles, the choice of a smaller world and the contradiction from Section 6 before consulting Lean. The reader objected that the passage from two smaller tests to the full test was too compressed. The original draft did not spell out why the spike passes in each smaller world. The reader also asked about instance relations, finite dependence and off-profile inputs. The author expanded Section 6 to show the two cases separately, specify the diagonal callback, state the quantifier order in the last inference, and explain the typing, guard and spike bounds. The [longer notes](../notes/four-inputs.md) give the change equation and constant case. This is the author's resolution. The reader did not certify the revision.

A separate formal reader found no concrete defect in the definitions or proof. The reader checked relational instantiation, the selection and extension steps, the witness and coordinatewise raw conversion. The finite tag assignment is an interpretation, not a syntactic restriction. Every free tag is bottom in the final use. The argument uses a specific free answer relation. Binding A or replacing the carrier by an arbitrary type is outside this result.

The original question still requires the connection to the source calculus. The bridge in [C002](../research/claims/C002.md) uses one computation of R. [Source limits](../sources/README.md) remain.
