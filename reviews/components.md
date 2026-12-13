# Review of closed components

13 December 2026 · [issue 46](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/46) · [C039](../research/claims/C039.md) · [Theorem 34](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/output/pdf/one-test.pdf#page=70)

These are independent internal Codex readings. The readers had no write access. They did not run the shared build. [Verification](../results/components.md) records the separate kernel check.

## First reading before Lean

A reader started with the [original problem](https://tlca.di.unito.it/opltlca/problem17.pdf) and the working paper, without consulting the files of the proof or earlier reviews. The reader recovered the three classes, the fixed points for the component tags, the two-stage test on the constructor and recursor, and the final inaccessible child. The reader did not initially accept the explanation of five steps.

- **Safety.** Is this a condition at every actual instance? Section 70 now gives the sign test in N itself. [Receiver](../formal/FrontierResearch/Diagonal/Receiver.lean) examines every arrow domain along the body's result spine. [Transfer](../formal/FrontierResearch/Diagonal/Transfer.lean) applies it to each negative universal.
- **Monotonicity.** Section 72 gives both directions for types with universals of one sign under a fixed assignment. The guarded equality uses safety separately for the reverse inclusion.
- **Coincidence.** At I the proof establishes coincidence on closed inputs. The reader asked about arbitrary sets of tokens in the predicate. Section 74 now explicitly derives Φ(U,L) = Φ(L,L) at every function because both sides quantify only over closed arguments. See [fixedPoint](../formal/FrontierResearch/ProperSubtree/Identity.lean).
- **Type application.** The old conclusion compressed the step from matching holes to arbitrary judgments. Section 75 now treats both policies, repeated holes, compound instances including under binders, weakening and substitution. The reader checked [Ready](../formal/FrontierResearch/ProperSubtree/Policy.lean) and [the positive-list proof](../formal/FrontierResearch/ProperSubtree/Positive.lean) after the first reading.
- **Answer candidate.** The result tag is outside the finite list and differs from N. Any candidate is therefore available there after adding the guard. [Law](../formal/FrontierResearch/ProperSubtree/Law.lean) checks both accessibility under the restricted policy and the raw equality independently.

## Separate reading against the sources

A second reader checked [the released revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f6be50f528a5b9f2dbca6a3c20917d79e93e01e0) against the TLCA question, the [1987 rule](../sources/mendler.md), the [1999 formulation](../sources/icfp99.md) and the actual imports. The reader checked the closedness and polarity of substitutions, guard transfer and equality at component tags, including the token-size recovery at I. The mixed example defeats the all-positive test. The selector refutes arbitrary unions only under the displayed allowed candidate. No mathematical defect was reported.

The reader described raw η as unconditional. More precisely the [conversion rules](../formal/FrontierResearch/SystemF.lean) carry no typing premise, but lifting the smaller term enforces freshness at both binders. The reader's observation that the scoped branch lacked central exports and records is addressed in the [combined revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c965e09f50824a1292737d49a273628deb3bea5a) and this record.

The initial paper read used SHA-256 `02319a26597d1b045c802120beee5c3b336186d4c94ccdff76bc22fabcbdbb27`. The revised source is pinned by the [verification record](../results/components.md). The paper addresses proper closed parts of N under the named conditions. It gives no theorem for all representations.

The reader checked the revised SHA-256 after these changes and reported no remaining mathematical issue in §§70–80. This is an internal review of the stated scope.
