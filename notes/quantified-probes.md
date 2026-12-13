# Finite tests of the identity at the quantified reader

13 December 2026 · [#70](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/70) · [Quantified.lean](../formal/FrontierResearch/SharedIteration/Quantified.lean)

**Result.** The exact constructor of [#62](finite-specialisation.md#follow-up-the-same-constructor-supports-recovery-and-iteration) admits no full recursor. The same holds for a variant whose continuation can consult a child at *two* different types. Both have the same open decoder and iterator. A closed term inhabits the required recursor type. This proof uses the signals of [#67](boolean-pairing-head.md) and the idea of testing the iterator field in [#69](iterator-probes.md). It does not use the proposed head simulation in #62 or the trace in #55.

## The two terms

Keep the types and all programs from the joint construction of #62.

    P X = ∀Z.Z→X                        K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B                  Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A                          N   = ∀A.H A→A

Write the constructor under the binders A, h:H A, B, f:B→A, g:A→B and l:L B as

    C p[A] h = h (ΛB.λf g l.f (l reader (λk:K B.k[N] v p))).

The reader field is unchanged. Only v:N→B varies. Write the original and second choices as

    v₁ n = g (n[A] h)
    v₂ n = l (ΛZ.λz:Z.n[B] (λq:Q B.g (n[A] h))) (λk':K B.g (n[A] h)).

The second choice reuses l. For example, a consumer selecting the first field at Z and z supplies the child with the displayed B-handler. A consumer selecting the second at k' receives the result through g. These are potential observations. No inequivalence of the two closed programs is assumed.

Use the decoder D and iterator I of [Joint.lean](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean). The decoder uses the first field of the outer l. The iterator sets A=B=Y, f=g=id and l=λs i.i k, so the inner l in v₂ also selects its second field. Both give v n = n[Y] h for this consumer. Hence for both constructors, with free arguments,

    D (C p) =βη p
    I[Y] k (C p) =βη k[N] (I[Y] k) p.

For the full rule we instead need

    R : ∀Y.(∀X.(X→N)→(X→Y)→P X→Y)→N→Y
    R[Y] s (C p) =βη s[N] id_N (R[Y] s) p.

A term of this type ignores s. It uses I with the step ΛX.λr:X→Y.λq:P X.r (q[U] id), where U=∀Z.Z→Z and id:U is polymorphic identity.

## A necessary test for a class of carriers

Use the structural type codes, candidates and [observation criterion](../formal/FrontierResearch/Joins/Criterion.lean) from #67. Let T=∀A.J(A)→A be closed and rigid. Rigidity means every compound type that can become T by closed substitution is already T. Fix any finite list of closed types different from T. For each i in the list use a [probe](../formal/FrontierResearch/BooleanPairing/Head/Probe.lean) uᵢ with uᵢ[i] ⊥ giving a ground signal and uᵢ[j] giving bottom whenever j differs from i. These are values in the model.

Let w be the constructor applied to bottom in this model. Allow all candidates except at T, where the candidate must contain w or at least one listed probe. **If the full law holds with a typed recursor, w cannot pass T under this policy.** This is the conclusion of `FiniteWatch.fails`. The test requires a separate proof of passing before one can exclude a constructor.

Indeed, suppose w passes. The policy then accepts arbitrary instantiations. A type variable uses its assigned candidate. At a compound instance equal to T, rigidity gives literal T, whose interpretation contains w independently of assignments because T is closed. A value passing T cannot signal at any listed i. Test it there with the candidate containing only bottom and the bottom handler. Consequently an admitted domain candidate at T for a map into T that preserves every signal must contain w. Otherwise the map sends a probe to a passing value with that probe's forbidden signal.

The test for preserving all signals is finite by conjunction. Apply the observation criterion with this test. The step, on a matching tag and positive test, calls its recursive argument at w and adds one node. Otherwise it gives bottom. The domain argument justifies this call. Typing gives an accessible result. On the actual identity at T the step succeeds. The open equation forces the result to equal its own one-node extension. This contradicts accessibility.

## Why both constructors pass

For N here [rigidity](../formal/FrontierResearch/FiniteSpecialisation/Descent.lean) follows from absence of any proper subtree closed in isolation. Use the list ∀Z.Z, ∀Z.Z→Z and ∀Z.Z→Z→Z. All three types are closed and different from N. Test the constructor at bottom. The outer reader passes since its head uses p[Z] z with p bottom.

For each current A and B choose one i in this list distinct from both. For example, with A the first type and B the third, the second probe suffices. At k[N] use the permitted candidate {⊥,uᵢ}. For either child in this candidate, n[A] and n[B] already give bottom before the supplied handlers are used. The expression g (n[A] h) therefore passes B because g takes every passing A-value to a passing B-value. In v₂, the reader argument of l returns bottom and the other argument returns g applied to bottom. Both pass. Thus l returns a passing B-value. This argument requires no strictness of g or l.

Now p passes P at the chosen candidate since p is bottom. The calls of k, the outer l, f and h pass by their respective predicates. Thus w passes N, contradicting the necessary test. The proof only uses model soundness from syntactic conversion to equality.

## Exact extent

- `noRule` allows arbitrary terms in place of the handlers supplied immediately after n[A] or n[B] in the two displayed forms. They can contain further uses of n. The enclosing calls of g, l and k stay fixed. The statement excludes the weakened open equation even for raw fillings. The positive typings and conversions are for the two explicit, typed constructors only.
- `sameStart` transfers the exclusion to any constructor agreeing with one of these at bottom in this model. The theorem does not assume observational equality as βη.
- This closes the fixed-constructor question in #62 independently of its simulation. It leaves the other constructors at N open. In particular, a finite list in the test is chosen **before** the arbitrary surrounding inputs. A single execution using finitely many types does not bound the observations of the entire family of executions.
