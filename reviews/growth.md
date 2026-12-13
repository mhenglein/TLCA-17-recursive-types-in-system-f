# Review of the growing bounds

13 December 2026 · [issue 44](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/44) · [C036](../research/claims/C036.md) · [proof commit](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/329c286887c63e951f4e0102e04144bbd38c35e5)

## Independent reconstruction

A fresh Codex reader worked from [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) and the paper alone, before opening any Lean, records or reviews. The first reading of the draft (LaTeX SHA-256 `dd5b397f07888c4ae5aa199aaaeb813a9b8b8b42d397d45437ca985a05f0392f`) reconstructed the limited carrier family, the transformation, the comparison in both directions, the two smaller tests, separation of the probes and the successor contradiction. The reader found no direct counterexample but asked for seven clarifications before accepting the paper proof.

1. [Section 62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9922be9ac05b340ff8559b8bf552e9c704a7da6e/output/pdf/one-test.pdf#page=62) now separates the starting stage n, the choice at m≥n and the final stage r≥m. All earlier arguments still pass at r. The offset can depend on the actual list, and the X input stays fixed.
2. Section 63 verifies the countable union for a fixed option and stage. Every token in the main coordinate comes from one summand, and no summand has activity past the bound.
3. Sections 63 and 64 specify diagonal tags of closed types. Key separation identifies each tag exactly. Arbitrary values remain available for raw conversion.
4. Section 60 now explains how the whole annotation or argument transforms in the variable and compound cases, and how type and term lifting handle both binders. Section 52 supplies the argument excluding new occurrences of the literal N after substitution.
5. Section 63 orders the dependencies. First the probes pass without typing the constructor. This admits the interpretation at N in each smaller test. Only after the constructor result transfers does the larger test admit its own interpretation at N.
6. Section 64 applies soundness to the open equation under arbitrary assignments of values. The step and probes may be semantic functions with no System F realization.
7. The reader suggested incomparability for the successor implication. Membership follows directly by reflexivity in the included singleton closure. The revised paragraph explains that incomparability is needed for the finite upper bound, where extra distinguished tokens would matter.

On rereading the [revised paper](../paper/one-test.tex), the reader accepted the argument on its stated scope. One precision objection remained. The reader proposed identifying the source index of q_d in the output before inferring the next guard. That inversion is unnecessary. The premise gives q_d directly in the value of the recursive call since y = R_* w_*. The guard at d then licenses the whole closure of q_{d+1}. I expanded both sides of this distinction in Section 64. Compare the two directions in [nextBound](../formal/FrontierResearch/Growth/Step.lean) and [unbounded](../formal/FrontierResearch/Growth/Self.lean).

The reader rechecked the final LaTeX hash `002daebcdbe9cf76febc702b2f67f46fec560748dcf3a110c92f1724b6b4885d` and agreed with both derivations. No dissent remains.

## Definitions, proof and source

A separate Codex reader checked the [question](https://tlca.di.unito.it/opltlca/problem17.pdf), [source comparison](../sources/diagonal.md), the paper and the Lean statements. The grammar and carrier agree. The term variable p has index 0 and g index 1 after adding Y. The reader checked that the step argument in [typedCall](../formal/FrontierResearch/Growth/Exclusion.lean) is a semantic term input, that the source specialization does not require extra positivity evidence and that neither parametricity nor observational equivalence supplies conversion. The reader agreed on the scope of both controls.

The first report gave an incorrect file location for two definitions. [Algebra.Law](../formal/FrontierResearch/Algebra/Law.lean) gives the open computation with both lifts. [Interaction.recursion](../formal/FrontierResearch/Interaction/Live.lean) gives the recursor type. Specialize the independent input of the constructor to F(N) and the step body to F(X), lifting past Y where needed.

The reader found that the new proof still lacked a dedicated verification receipt. The [early milestone](../results/lean-milestone.md) concerns an older commit. The [new record](../results/growth.md) identifies the clean checkout, proof commit, exact axiom sets, replay, publication files and hashes. The integrator ran these checks separately from static review. The reviewer then confirmed both definition paths and the exported statement, checked the revised Section 64, and matched the clean proof checkout, replay log, paper files and hashes to the receipt. No proof-correspondence objection remains.

## Independent attack on the boundary

A third Codex reader attacked the arrow induction. At ∀Z.Z→B the semantics admits a function sending the tag for each letter i to a different singleton, ignoring the term input. For any offset b and stage n, choose i=n+b. Each individual answer has finite support, yet no one bound works. The [formal witness](../formal/FrontierResearch/Growth/Control.lean) confirms this. A bounded alphabet alone gives no proof for the unrestricted quantifiers. [Issue 45](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/45) keeps that extension separate.

All readings were internal. They establish no outside acceptance, priority or general impossibility.
