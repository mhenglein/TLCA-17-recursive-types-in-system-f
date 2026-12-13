# One constructor escapes every list of the original probes

13 December 2026 · [Issue 71](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/71) · [Lean](../formal/FrontierResearch/OpenQueries/Escape.lean)

**The proposed uniform extension of [#70](quantified-probes.md) is false.** There is a single closed constructor C at Joint.N with open recovery and exact iteration such that for every finite list of other closed types, C applied to semantic bottom fails the restricted carrier test of #70. The constructor is fixed before the list. The necessary condition for a full recursor in #70 still holds. Its conclusion can occur even at this concrete constructor.

## A choice of type inside the continuation

Use [the joint decoder and iterator](finite-specialisation.md#follow-up-the-same-constructor-supports-recovery-and-iteration) from #62. The types are

    P X = ∀Z.Z→X                         K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B                   Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A                           N   = ∀A.H A→A.

Only the argument v of k[N] changes. With A, h:H A, B, f:B→A, g:A→B and l:L B in scope, use

    C p[A] h = h (ΛB.λf g l.f (l reader (λk:K B.k[N] v p)))
    v n = l (ΛZ.λz:Z.g (h (request n))) (λk':K B.g (n[A] h))
    request n[D] a b l' = a (n[D] (λq:Q D.b (n[A] h))).

Here request n:Q A, a:D→A and b:A→D. The reader field is unchanged. It uses p[Z] z at its head. The decoder discards the changed field. The iterator uses l = λs i.i k, so the second use of l also discards the part with request. Thus for independent open arguments

    decode (C p) =βη p
    runI[Y] k (C p) =βη k[N] (runI[Y] k) p.

The [program check](../formal/FrontierResearch/OpenQueries/Term.lean) includes closed typings and both open equations with endpoint typing. In #70 the immediately visible types of the child were A and B. Here the same h chooses D inside request. A single invocation of h in the model can ask for every type in a given list.

## The test

Use [the structural interpretation of #70](../formal/FrontierResearch/SharedIteration/Quantified.lean). Write w = C ⊥ and let S be any finite list of closed types different from N. A candidate at N must contain w or some uᵢ with i in S. These original pulses respond at their own type even on the bottom handler. All other candidates are unrestricted. Bottom is in every candidate. Raw application is monotone for inclusion, denoted by ≤.

Choose the following answer candidate E. Put t₀ = ⊥ and tₙ₊₁ = node(tₙ) as in [the tower argument](shared-iteration.md#the-actual-stages). Let E contain x if x ≤ tₙ for some n. Taking a node preserves E. The towers increase, so E is closed under finite unions by taking the greatest of finitely many bounds. No member of E shows the ground token. A marked node tested at projection zero gives bottom, whereas the ground token remains visible under application. If x belongs to E then node(x) ≤ x is impossible. Otherwise every tower lies below x, contradicting tₙ₊₁ ≰ tₙ at a bound n for x. See [Gate.lean](../formal/FrontierResearch/OpenQueries/Gate.lean).

Choose R = other N, a closed type distinct from N. The following semantic operations need not be System F programs. All unions are unions of token sets. The finite observation proofs and closure under entailment are checked for every operation.

    k*[X] j p = node(j w) if X is N and j uᵢ shows ground for every i in S,
                 ⊥        otherwise
    l* s i    = s[R] ⊥ ∪ i k*
    h* q      = q[R] id id l* ∪ ⋃{ q[i] id id ⊥ | i in S }.

First k* passes K at E. On success j takes the chosen candidate for N into E. No listed pulse can be in that candidate since its image shows ground. Thus w is in it and j w passes. This includes an empty S. Next l* passes L at E, by testing s at R and bottom and using the previous result on i. Finally h* passes H at E. In all tests of q use E for its inner answer, so both identity functions pass. The tests at R and the listed types are available since none equals N. See [Handler.lean](../formal/FrontierResearch/OpenQueries/Handler.lean).

## The contradiction

Put x = w[R] h*. If w passed N, x would lie in E. In the first branch of h* the constructor receives B=R, f=g=id and l=l*. Its iterator field is supplied k*. Call the resulting map j. By the definition of l*,

    j n = h* (request n) ∪ n[R] h*.

For each i in S, the i branch of h* on request uᵢ tests uᵢ[i] on a handler which contains bottom. By monotonicity the signal remains visible. Hence j uᵢ shows ground. The very same j also satisfies x ≤ j w by its second summand. For example, with three different listed types the first summand exposes all three signals while the second retains the child at R.

The test at k*[N] succeeds. The main branch of the outer h* therefore gives

    node(x) ≤ node(j w) ≤ x,

a contradiction. [Evaluation.lean](../formal/FrontierResearch/OpenQueries/Evaluation.lean) proves the two facts about j and [Escape.lean](../formal/FrontierResearch/OpenQueries/Escape.lean) proves the loop and failure of membership.

## Limit

This construction adapts the idea of the [mixed example in C032](../research/claims/C032.md) to the fixed quantified reader with both open equations. It passes the unrestricted interpretation by typing. It defeats **every** finite list in the precise policy of #70, without any size bound on S. It does not decide whether C supports full recursion. The next test should use the fact that the handler supplied to n[D] ignores q. A probe that queries its handler can behave differently from a signal already visible at bottom.
