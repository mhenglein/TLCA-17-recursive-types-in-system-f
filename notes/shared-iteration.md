# A shared constructor with unbounded diagonal stages

13 December 2026 · [#68](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/68) · [construction](../formal/FrontierResearch/SharedIteration/Example.lean) · [stage proof](../formal/FrontierResearch/SharedIteration/Towers.lean)

**Theorem.** There is one finite closed System F type N with a closed constructor C, decoder D and iterator I satisfying both open equations below. The constructor gives shared pairing. In every unary [Tags interpretation](../formal/FrontierResearch/Tags/Typing.lean) with the indicated codes and tag zero allowed, its own diagonal stages increase strictly and pass the test for N. No closed passing value bounds them all. This answers the last question in [the mixed test](polymorphic-matching-mixed.md) about replacing arbitrary sequences by actual constructor stages, under the assumption of shared pairing alone.

The example combines the [joint package from #62](finite-specialisation.md#follow-up-the-same-constructor-supports-recovery-and-iteration) with the Boolean operation from [#60](boolean-pairing.md) and the stage definition from [#66](polymorphic-matching.md#full-recursion-rules-out-positive-occurrences-of-the-final-variable). The iteration step lacks the argument X→N. The follow-up [two-probe test](iterator-probes.md) excludes the full rule at this C. The question for other constructors on N remains open.

## One constructor for two equations

Write Bool = ∀Z.Z→Z→Z, with first and second selectors true and false. Use

    F X = Bool → X
    K A = ∀X.(X→A)→F X→A
    L B = F B→(K B→B)→B
    Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A
    N   = ∀A.H A→A.

For p:F N, arbitrary Y and k:K Y the equations are

    D (C p) = p
    I[Y] k (C p) = k[N] (I[Y] k) p.

All equalities in this section are term and type βη in System F. A definition by displaying the result at fresh arguments stands for the corresponding abstractions. For f:B→A and g:A→B define M(f,g):Q B→Q A by

    M(f,g) q[S] u v l = f (q[S] (g ∘ u) (v ∘ f) l).

The final argument l:L S passes through unchanged. Define

    C p[A] h = h (ΛB.λf:B→A.λg:A→B.λl:L B.
      f (l (λb:Bool.(p b)[B] (λq:Q B.g (h (M(f,g) q))))
           (λk:K B.k[N] (λn:N.g (n[A] h)) p))).

The iterator I[Y] k y is y[Y] h with h t = t[Y] id id (λs i.i k). On C p it takes the second field. Substitution gives k[N] (λn:N.n[Y] h) p, as required.

To decode at b:Bool and r with k:H r, use W r = (r→r→r)→r. Let pair x y = λs.s x y, δ x = pair x x, and let π and ρ project the first and second entries. Put

    D y b[r] k = π (y[W r] h)
    h t = pair (π (t[r] δ ρ (λs i.s b))) (k (M(π,δ) t)).

On C p, the first entry selects the reader. The two projections with δ give the identity, leaving

    (p b)[r] (λq:Q r.k (M(π,δ) (M(δ,ρ) q))).

Expanding M twice cancels πδ on the output, ρδ in the first argument and πδ in the other. The resulting handler is η-equal to k. Abstract over k, r and b and contract η to obtain p. In particular C (λb.b[N] x y) has projections D (–) true and D (–) false on independent open x,y. These same programs work at every depth.

## The actual stages

In the model, ⊥ is the empty set of tokens, application is monotone in both arguments and every candidate contains ⊥. Use an arbitrary code family with closed codes and code 0 equal to ⊥. Only tag 0 is required to be allowed. Write c for the denotation of C. These are exactly the [diagonal and stages](../formal/FrontierResearch/PolymorphicMatching/Descent.lean) of #66.

    d x b = b ⊥ x x
    a₀ = ⊥
    aₙ₊₁ = c (d aₙ).

The first selector applied by d returns its first entry. When aₙ passes N, testing a Boolean at tag zero with the candidate for N shows d aₙ passes Bool→N. Typing of C gives the next stage. All are closed under entailment. They increase by monotonicity.

Use the candidate of [finite towers](../formal/FrontierResearch/PolymorphicMatching/MixedBoundary.lean) t₀ = ⊥, tₙ₊₁ = node(tₙ). No tₙ₊₁ is contained in tₙ. Indeed projecting the child n times would put a marked node below ⊥. The step

    tick[X] f p = node(f (p true))

ignores the tag. It passes K at the tower candidate because true passes Bool at every assignment and f takes a passing argument to a finite tower. Finite dependence of the semantic functions and closedness of tick are verified explicitly. Write count for I at tag zero applied to tick. Typing implies that count sends every closed passing value of N to a finite tower.

The open equation of the iterator is valid for the actual argument d aₙ. Its result is

    count(aₙ₊₁) = node(count(aₙ)).

Induction gives tₙ ⊆ count(aₙ). For instance the first two positive stages give at least one and two nodes. No assumption about count(⊥) is needed. If a closed passing x contained every stage, write count(x) = tᵢ. By monotonicity tᵢ₊₁ ⊆ count(aᵢ₊₁) ⊆ tᵢ, a contradiction. Equality of adjacent stages would make all later stages equal to that stage and hence bounded.

## Scope and checks

- `Binary.types`, `openTypes`, `reader`, `shared` and `iterateLaw` check the terms, the open split and both equations. The first draft retained a type index from the quantified reader after replacing its two binders by one Boolean argument. The checker rejected it. The transported package now uses the actual B index.
- `SharedIteration.noBound` only needs the closed constructor and iterator types and their equation. `stages`, `separated` and `exampleStages` give the passing stages, strictness and the common example. The stages are model values, not an enumeration of closed System F terms. These statements concern the given model construction. They do not rule out a different interpretation.
- The [follow-up](iterator-probes.md) tests the simultaneous identity and recursive call in the full step. A proof using the bound must exploit more than open pairing and iteration. The argument does not imply that a different constructor at N satisfies or violates the full rule.
