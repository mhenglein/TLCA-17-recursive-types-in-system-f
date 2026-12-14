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

## Result

[C125](../research/claims/C125.md) proves the forced test for **every** representation at F. It also excludes every representation for F in either of two syntactic classes. At the earlier H it excludes the entire sequence

    Jₘ = ∀Y.(Hᵐ(Y)→Y)→Y,      m ≥ 1.

Here H⁰(Y) = Y and Hᵐ⁺¹(Y) = H(Hᵐ(Y)). For F the exclusion includes m = 0 as well. These are open βη statements for arbitrary closed typed programs. TLCA 17 remains open.

### What is forced at any T

Use the [full open law](../research/claims/C100.md), now with F in place of H. At Y = F(T) take the step

    ΛX.λj:X→T.λr:X→F(T).λp:F(X).
      ΛA.λk:H(A)→T→A. p[A] (λh x.k h (j x)).

Specialization in [Body](../formal/FrontierResearch/NestedChoices/Body.lean) gives the step at X = T on the identity, recursive call and payload. The step ignores the recursive call. Its two term abstractions around k disappear by term η. The result reduces to p by both kinds of η. Thus the constructor is part of an open split F(T) ≤ T.

Keep the C124 frame and policies. A pair p of sets of infinite bit strings specifies a policy. A carrier token distinguishes the pairs if it passes at the root exactly for disjoint sets. A restricted token has type demands made only of 0 after any sequence of projections to a term or type result. Empty bags are permitted.

In [Demand](../formal/FrontierResearch/NestedChoices/Demand.lean) start at F(T) with the C124 child using one H(Y) demand, skipping the entire T argument. For each string s on the left the H input passes iff s is absent from the right. No membership condition at T is needed. The first encoded token therefore distinguishes the pairs. For any carrier token z take a new layer with label 0 and a single handler, skipping H(Y), taking z and returning y with label 3 on an extra type slot. The final result is y. The fixed predicate at 0 fails everywhere at the root and passes everywhere at the tips. This layer therefore reads z at the root by double negation. The extra slot on the handler makes it compare automatically in the relation allowing only 0. The whole layer fails that comparison. By C122 every output of its trace is restricted.

Use one C117 injection throughout. Apply this second construction to the first encoded token. **One restricted token at T must distinguish all the pairs.** This removes the premise in C124 that the representation itself can supply a distinguishing test before copying.

### What can be checked with countably many answers

For each pair p suppose U(p) is a predicate of worlds and tokens. Call it stable here if some bit string c(p) suffices for this implication for every p,q.

    c(p) = c(q)    implies    U(p) ⊆ U(p ∪ q).

Unions are coordinatewise. Inclusion is at every world and every token. All data are arbitrary sets. There is no effectivity condition. [Codes](../formal/FrontierResearch/NestedChoices/Codes.lean) combines countably many strings into one. In particular one can include the entire truth table of U(p), since this web and frame are countable. By C124 no distinguishing token can occur in a stable carrier. For the restricted variant it suffices to have the implication on restricted tokens alone.

The following rules give a [grammar](../formal/FrontierResearch/NestedChoices/Grammar.lean) B(n,sign). Work with de Bruijn indexing, and separate a prefix of n arbitrary input predicates from the older fixed environment. For each fixed environment the **same** record must work uniformly over all assignments to that prefix. Plus requires the inclusion displayed above and minus the reversed inclusion.

* Variables work at either sign for any n.
* Arrows preserve n and reverse the sign on the domain.
* A negative universal takes a negative body at n+1.
* A positive universal at n = 0 takes a positive body at n = 1.
* A positive reader P(V) = ∀Z.Z→V is allowed wherever the positive V is allowed, with Z fresh.
* From B(n,sign) on V obtain B(n+1,sign) on the lifting of V past a new variable at index zero. Thus an independent subexpression may ignore the entire prefix and restart.

In [Blocks](../formal/FrontierResearch/NestedChoices/Blocks.lean) the negative universal uses inclusion of the choices in the union. At a positive universal each choice on the union is supplied by one side. Include the truth table of this whole universal in the record. This is possible at n = 0. The common record gives truth on either side and the body record works for the chosen assignment. At a positive reader the constantly true option already covers a full new demand bag at either varying label. This suffices without recording every assignment. Weakening uses the substitution identity for lifting.

The first excluded class is [Path 0](../formal/FrontierResearch/NestedChoices/Spine.lean). Starting at n = 0 follow the result path. At an arrow require its domain in B(n,minus) and continue on the result at n. At a universal continue at n+1. One may stop whenever the remaining type is in B(n,plus). The rules allow variables as stopping points. All the result-path choices at a restricted token can be repeated on either side. At a nonempty demand the predicate at 0 is fixed. For an empty demand use the same predicate. This proves the required inclusion for restricted tokens.

### A bound at a fixed argument of a proper subexpression

The second excluded class consists of C(D) = ∀Y.(D(Y)→Y)→Y with D positive in Y and in B(0,plus) when Y is a free parameter. This tests D **with Y held fixed**. It allows H applied any number of times, Church products, readers, W and arbitrary combinations of these on Y. H starts a new positive block. Its handler is negative, its P(X) demand is a positive reader, and the earlier argument of H is lifted twice. There is no uniform bound on the number of changes of sign or on the number of quantifiers.

In fact for any D monotone on cones of worlds in Y, if F(C(D)) ≤ C(D), then for **some fixed persistent Y** the family interpreting D(Y) cannot be stable. Positivity suffices for monotonicity by [Church](../formal/FrontierResearch/NestedChoices/Church.lean). Agreement at the tips follows for every D from C124.

For the proof suppose all these families are stable. Use the [intersection argument](choice-unions.md#why-arbitrary-sets-of-separate-calls-are-insufficient-at-j) with D in place of H. At the empty outer demand record the stable codes for D at the canonical least assignments for all worlds and finite lists of heads. There are countably many and each assignment is persistent. If a premise holds on one side at that assignment then the code gives it on the union. Monotonicity gives it at the original assignment as in C124. At a fixed outer demand use just the code for D there. [Unrestricted](../formal/FrontierResearch/NestedChoices/Unrestricted.lean) checks both cases. Disjointness is again impossible. This step would not follow from a bound only on the number of individual tests used in any single run.

For the [original H result](../formal/FrontierResearch/NestedChoices/Towers.lean), a token at Jₘ already distinguishes the pairs for m positive. Start with C124's H(Y) input and add m−1 C124 layers above that input while Y still denotes the string predicate. Each preserves the test at the root. Thus a split H(Jₘ) ≤ Jₘ forces a restricted distinguishing token by the copy theorem. The same upper bound contradicts this. No second change of the body is made for different m.

### Why the conclusion does not cover arbitrary representations

Write [x,z]w for a term slot with demands x,z and result w, _w for an empty term slot, and ρᵢ for a singleton type slot. At W(J) one can retain **all** tests of J at all worlds of this family through an empty root. [Inner](../formal/FrontierResearch/NestedChoices/Inner.lean) uses the following tokens, writing ρ∅ for an empty type slot.

    v       = ρ₃ y
    s       = ρ∅ (_ _ _ v)
    u       = ρ₀ ([s]y)
    r       = ρ∅ ([[u]y]y)
    inner z = ρ∅ ([[z,r]y]y)

The predicate at 0 treats v like y, so u passes at H(Y) for every Y, making r always pass at J. The last token at W(J) passes iff z passes at J. For necessity choose the predicate constant in its token coordinate whose truth at each world is exactly the test of z there. It is persistent. For sufficiency use persistence of the test at z. In the C122 comparison allowing only 0 the auxiliary r fails self-comparison, so the request with **two** inputs compares and the whole token fails as required. Therefore inner applied to the C124 child is restricted and distinguishes the pairs.

A [different relation](../formal/FrontierResearch/NestedChoices/Challenge.lean) still excludes this specific copy as a program trace. Allow just the pairs (1,1) and (2,2) and compare no leaves. The new outer layer at F(T) compares automatically because 0 fails. The child fails comparison since the handler at 3 compares automatically and the guards at 2 and 1 match. So the two-input request in the display compares and the whole token fails. No choice of raw programs can supply that trace. This does not address all possible outputs at W(J).

### Testing the two recovery and iteration examples

For both Joint.N and Binary.N write Q(Y) for their fold input. It has the form

    ∀B.(B→Y)→(Y→B)→L(B)→Y.

[Both Q expressions](../formal/FrontierResearch/NestedChoices/Controls.lean) lie in B(0,plus) with Y held fixed. Yet neither is monotone in Y. This is a real obstruction to dropping the positivity condition on D. We checked the following example at the actual types. The existing recovery and iteration equations at their own reader bodies are unchanged.

At labels 1 and 2 use a [test](../formal/FrontierResearch/NestedChoices/Readers.lean) giving the B→Y map the two requests y to y and d to d. Give the Y→B map the request d to d. Skip L. Return y. The two maps can pass jointly at a world iff B implies Y at y and B agrees with Y at d on the entire cone from that world. At a tip this test always passes since B accepts y there. At the root, with Y rejecting y, failure requires an actual string choice matching Y at d. In particular at label 1 with a string s available, the constantly false Y passes and the larger left string predicate for s fails. Both assignments are persistent.

Reindex the right set by bitwise complement. Thus its string predicates implement the same coding of the **original** strings as on the left. Use an empty root, final y and two fold calls returning y, one for each of these two tests. The [auxiliary input](../formal/FrontierResearch/NestedChoices/Gate.lean) on both calls is a Q test at label 0. Ask B→Y for y to y and Y→B for an empty argument returning ρ₃ y. This input always passes. At the root the second map fails. At the tips the first forces Y on y. It makes the paired comparison allowing just 0 work for the whole token, also for pairs of distinct calls.

At failure of the fold the final y cannot be failing at a tip, by the tip observation above. At the root some Y rejecting y must make both tested Q inputs fail. The two selected strings therefore agree. Conversely use their common string predicate for Y. This proves [disjointness](../formal/FrontierResearch/NestedChoices/Coincidence.lean) for the reindexed family. Reindexing commutes with unions, so no countable record as above works even at this one restricted token.

For the two different requests, allowing only diagonal pairs of labels would leave a cross comparison unchecked. Instead allow **all four** pairs in {1,2} × {1,2}, still comparing no leaves. The two test inputs now fail comparison in all four combinations. Hence all clause pairs compare and the whole observation fails comparison. The F layer compares automatically. [No trace](../formal/FrontierResearch/NestedChoices/Controls.lean) from such a layer can use this observation. No step assumes that the reader programs are F programs.

### The next question

A restricted observation at an independent inner J can preserve the desired choice, and a mixed fold can force two predicates to match via its two maps. These examples also exhibit why the particular comparison allowing only 0 is insufficient. Can a different observation reproduce the whole test **and** the entire family of raw comparisons and price constraints forced by the same programs? The current exclusions do not settle that question.
