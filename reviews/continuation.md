# Review of the continuation argument

13 December 2026 · [issue 30](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/30) · [proof b6b89f0](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b6b89f08d9142315bcbecef4672f33d05838151e)

## Attempts to falsify the approach

An independent normal-form reader challenged an assumption about the head variable. Typing alone permits a successor that calls the predecessor directly. Take M = ∀B.B→B→B and write F b = ΛB.λx y.b[B] y x. Then F(F b) =βη b. At N = ∀A.(M→A)→A the term s n = ΛA.λk.n[A] (λb.k(F b)) is an involution by βη. Such a successor misses neither z nor any other value. Taking n = s z in the successor equation conflicts with the zero law. This example rules out an argument just from injectivity. The proof uses [both laws](../formal/FrontierResearch/Stream/Raw.lean).

At the other extreme, extracting just n[M] id loses information. Write send u = ΛA.λk.k u. Extraction gives the same M on n and send (n[M] id). Their long normal forms have different heads. Applying the open successor law with f fresh would identify the two inputs under f if the successors were equal. The checked argument covers arbitrary successors, without assuming either head form.

A semantic reader checked the stored-slice repair. They also proposed lifting the Church successor and its predecessor as a control. On challenge the reader withdrew the claim of an open left inverse. Evaluating predecessor after successor at an open n leaves n instantiated at an auxiliary type, with extra arguments. The [raw collision](../formal/FrontierResearch/Stream/Church.lean) independently excludes a left inverse of the usual successor. We do not turn a calculation on numeral constants into an equation on a variable.

Both readers flagged extra inner binders. For example take M = ∀B.∀C.(C→C)→C→C. A private choice at B and a default choice at C can still distinguish the whole sequence of Church numerals. Counting the rows for every tag tuple by the same finite argument would fail. The checked claim imposes just one inner binder.

## Independent formal review

A separate reader inspected the [original statement](https://tlca.di.unito.it/opltlca/problem17.pdf), source comparison, definitions, new public declarations and supporting proofs at b6b89f0 without building. They verified the open equations and closed typing premises in [Case](../formal/FrontierResearch/Stream/Case.lean), the unrestricted type instances in binary typing, and the use of raw conversion soundness. They reconstructed the nonempty answers, callback representation, recovery of the full inner relation, four-row collision and descent. They agreed the example lies beyond both earlier grammars and has infinitely many rows at both types. They found no semantic counterexample or missing hypothesis for this family.

The reader requested a notation clarification. Here M is the argument of the callback. Both position types of [C021](../research/claims/C021.md) equal N. The separate type of sequences in the resulting embedding is (N→E)→O. We clarified this distinction in the claim and the manuscript. The [source specialization](../sources/stream.md) at G remains an ordinary derivation. Neither a full translation nor a negative answer for arbitrary positions follows.

They also flagged that the proof commit alone lacked the records, reviews, receipts and generated index. These accompany the integration revision. Replays are the integrating author's separate checks, not evidence of a second implementation.

## Reconstruction from the paper

A fresh reader read [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) and §§27-29 of [the manuscript](../paper/one-test.tex) without Lean. Draft SHA-256 `bf5bbb0dd8784c98db7dee664ce57b0b1d00dc36e00864b9af2fd0ebbd6235be`. They recovered the finite inner rows, the tag-0 equality, the two comparisons and the four-row argument. Two points needed more detail.

1. Why can each callback have its own witness? Every test of the witness pair at M sees only their applications to the two possible tags. These applications coincide with the two identity samples at each tag. The new text carries out that replacement.
2. They objected that the stated reflection only gives a comparison of the predecessors on callbacks returning Q. This is a real distinction. One cannot directly replace the relation at the default tag with just that test. They suggested propagating a weaker relation. Such propagation would require a new argument since unrestricted typing still needs all default candidates. It is unnecessary.

   In descent from stages r+2 and l+2 the immediate predecessors are themselves s applied to stages r and l. Hence the weak comparison from reflection has exactly the premise needed for recovery on r and l. The resulting tests of the identity samples reassemble the full relation at stages r+1 and l+1. At the last step only the greatest callback at tag 1 is needed. This is the [checked double-successor lemma](../formal/FrontierResearch/Continuation/Reflect.lean). The revision makes its indices explicit.

The reader rechecked SHA-256 `a6df4e4eb69f900defb58b5a69bfbf393edb032250b0767ee212ca4f51c619ab` without Lean. They confirmed the witness paragraph and indexed descent, including zero descent steps when i = 0 and the final private-tag reflection. They reported no remaining material objection to this restricted theorem.
