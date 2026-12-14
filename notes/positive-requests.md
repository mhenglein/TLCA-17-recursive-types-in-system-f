# Testing the positive binders with a choice of requests

14 December 2026 · 17-ARBITRARY · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7694072282) · [C100](../research/claims/C100.md) · Base 5f6a7f0bb6485890e74129b048f7059c8a647073

## Route before implementation

Assume the open split H(T) ≤ T of C100. Use more fresh type tags i than universals on the result spine of T. At i allow every proper subset of a finite set M containing bottom, still requiring bottom, and an upper set U obtained by adding one new marker. The large policy permits M itself at every i. The smaller policy for i removes just M at i.

Seek a semantic hᵢ : H(T) which passes in the smaller policy and fails in the large one. At answer tag i test a handler on finitely many bottom arguments with different hidden tags. Fire when all nonbottom keys of M are visible in their respective results. Return the new marker on firing and bottom otherwise. No strict subset permits firing. At U the answer is allowed, and at M a handler choosing the requested keys by tag should witness failure. The split turns each hᵢ into a graph tested at T.

At a further fresh tag b admit just two-element candidates, one for each i, consisting of bottom and the code of i. Use a map sending each such code to the corresponding encoded hᵢ and bottom to bottom. With bottom payload, the exact request equivalence tests whether **at least one** encoded hᵢ passes T. This gives one graph in all smaller interpretations and outside the large interpretation.

Transfer one failed large test to a smaller policy at a tag not chosen on the outer spine. The desired sufficient hypothesis is imposed only on positive off-spine universals. At ∀Z.S either Z occurs solely negatively in S or every domain on the result path is Z itself or uses Z only negatively. In the first case use U. In the second retain just the inputs for direct Z domains. Choose M larger than all such finite counts. The remaining domains survive by variance. Compare [C033](../research/claims/C033.md), which required a special carrier shape to get its probes. Test both recovery and iteration packages. Independent signs are not sufficient unless forced at the same binder.

## Checked result

Use H, the split e,d, wide tags and the graph interpretation of [C100](carrier-amplification.md#checked-reduction-and-membership-test). The [new restriction](../formal/FrontierResearch/PositiveRequests/Syntax.lean) is on positive universals off the spine of **the original carrier T**. Along a result path follow arrow codomains and universal bodies. The spine is the path starting at the root.

A split forces a positive universal ∀Z.S off the spine such that

1. Z occurs positively in S, and
2. some domain on the result path of S is different from the single variable Z and uses Z positively when counted from that domain.

In particular the occurrence in (2) is negative in S. These two occurrences belong to **one binder**. [C100](../research/claims/C100.md) also applies, at a negative binder. Neither property is sufficient.

### A choice between tests

The [choice construction](../formal/FrontierResearch/PositiveRequests/Choice.lean) also works for infinitely many alternatives. Take a set of indices S consisting of types i. At a wide tag b require each permitted candidate to contain code(i) for some i in S. Conversely permit each two-element predicate containing just bottom and one such code. For any family of closed graphs fᵢ use a graph j that returns fᵢ on code(i) and bottom on bottom. At arbitrary x it returns a token when some key(i) belongs to x and that token belongs to fᵢ. This has finite support token by token.

Use the [exact request](carrier-amplification.md#the-exact-request) h[A]s = s[b] j ⊥ ⊥. The graph e h passes T iff **some** fᵢ with i in S passes T. In one direction use a code in the required candidate. In the other use the two-element candidate and passage of bottom at every type. All type instantiations of e,d stay valid by the wide tag condition.

### Realizing each alternative

The [implementation](../formal/FrontierResearch/PositiveRequests/Boundary.lean) reuses the existing [C033](../research/claims/C033.md) palette. This changes the initial plan only in the predicate family. M contains bottom and **all** structural type codes. U is the total predicate. The smaller choices are M with one code removed, one choice per j in a finite list L of distinct closed types. At each of more than count(T) different wide tags i, allow M, U and every such smaller choice. Count only the universals on the main spine of T. At a further wide tag b require a candidate to contain at least one code of these i. All other tags are unrestricted. This is the large policy. For each i, omit M at that i alone to form a smaller policy. U is available everywhere since the set of alternatives is nonempty.

H(T) itself has exactly the handler shape used in [the earlier probe](../formal/FrontierResearch/Joins/Probe.lean). At result tag i it returns the greatest graph if the same handler, run at each j in L with the remaining inputs bottom, returns a graph with key(j). Otherwise it returns bottom. The test has finite support because L is finite. The probe passes H(T) in the smaller policy for i. The test cannot fire on the candidate missing the code of j, and U accepts every result. At any other result tag it returns bottom. In the large policy the handler returning the supplied tag after ignoring the remaining arguments passes at M, yet the probe produces the greatest graph, outside M. Thus each probe fails H(T) in the large policy.

Take fᵢ to be e applied to this probe. The open split reflects membership of every closed graph. By the preceding disjunction, **one graph** passes T in every smaller policy and fails it in the large policy. This uses the common H request in place of a prescribed spine of T. There is no need for the reader-argument permutation of the earlier ordinary route.

### Why the spine cannot account for this

Suppose each positive universal ∀Z.S off the spine has Z only negative in S, or else every result-path domain in S is Z or uses Z only negatively within the domain. Choose L longer than the largest number of arrows on any such result path. [The finite bound](../formal/FrontierResearch/PositiveRequests/Syntax.lean) takes the maximum over the whole type, so this also covers an empty list of binders.

At a missing M test for the first kind of binder use the available total predicate and variance. For the other kind retain an actual direct input at each direct Z domain. Domains negative in Z still pass when shrinking M. In any putative failed test the finitely many direct inputs cannot require all the codes from L. Omitting an unused one preserves both the inputs and the final failure. Thus the smaller choices recover the M test. The [polarity induction](../formal/FrontierResearch/Joins/Transfer.lean) now takes every large passing spine argument to a smaller passing argument at the same variable assignments.

[Follow one failure](../formal/FrontierResearch/PositiveRequests/Spine.lean) of the large interpretation at T. Fix all choices on the outer spine before selecting i. There must be an i unused on that spine. The same failure survives in its smaller policy by the preceding argument. This contradicts passage in **every** smaller policy. Reversing the order of the choices of i and the failed test would not prove this.

### Boundaries

The [sample](../formal/FrontierResearch/PositiveRequests/Controls.lean) is

    I = ∀Z.Z→Z
    T = ∀D.(∀X.(X→D)→P X→I→D)→D.

Both H program types are inhabited. The sample has a proper closed subtree, fails the negative-binder hypothesis of C100, and fails the unmixed restriction of C032. The new condition excludes all full H solutions there. Its use of I illustrates the direct Z case.

Both actual packages pass the necessary conditions. In their shared positive ∀B binder, the domain B→A supplies a positive occurrence of B in the binder body, and A→B is a nondirect positive use within a domain. The negative binder for iteration also lies beyond the previous restriction. Both input recovery and iteration still hold on their original open variables.

The new condition uses the H split. It does not assert a consequence of full P alone. The remaining question is whether a mixed binder can implement the common test on arbitrary first maps, including values whose behavior differs at two fresh handlers.
