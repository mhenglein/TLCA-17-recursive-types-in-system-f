# Passing the whole package to the outer handler

13 December 2026 · [#73](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/73) · [Lean statement](../formal/FrontierResearch/LivePackage/Samples.lean)

**One fixed typed constructor escapes the pulse test of #70, the handler test of #72 and mixtures of these probes.** These are the policies `FiniteWatch.V`, `Active.W` and their combinations in `Live.policy` using `inspect`. It keeps open recovery and exact iteration. The later [two-interpretation proof](layered.md) excludes the full recursion equation for this constructor. The stronger result below explains which changes of probes still leave the same difficulty.

## The term

Keep [the joint reader](finite-specialisation.md#follow-up-the-same-constructor-supports-recovery-and-iteration) of #62 and the outer form in [#71](open-queries.md).

    P X = ∀Z.Z→X                         K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B                   Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A                           N   = ∀A.H A→A
    C p[A] h = h (ΛB.λf g l.f (l reader (λk:K B.k[N] j p)))
    j n = l (ΛZ.λz:Z.g (h (request n))) (λk':K B.g (n[A] h))
    request n[D] a b l' = a (n[D] (λq:Q D.b (h (carry q))))
    (carry q)[E] u v l'' = a (q[E] (b ∘ u) (v ∘ a) l'').

Here a:D→A and b:A→D. Only the handler inside request changes. Its q now reaches h directly via carry. The [previous induction](handler-probes.md) needed every path to reach n[A] before it could use q. Its arbitrary final argument cannot remove that call.

The decoder discards the modified field. The iterator selects the other arm of l at both occurrences. With free p, Y and k the same equations follow.

    decode (C p) =βη p
    runI[Y] k (C p) =βη k[N] (runI[Y] k) p.

[Term.lean](../formal/FrontierResearch/LivePackage/Term.lean) checks typing and both conversions. The step for full recursion would have to receive the identity into N as well as the unchanged recursive call at Y.

## A test using arbitrary samples

Let w = C ⊥. In the structural model choose R = other N. With inspect q = q[R] id id ⊥ as in #72, call a closed semantic value x detectable at i if

    x[i] inspect shows the ground token.

Fix any finite list I of closed types other than N and any finite list S of closed semantic values, each detectable at some i in I. Repetitions are allowed. If I is empty, S must be empty. At N admit candidates containing w or some x in S. At other types allow all candidates.

1. For **any** constructor with a typed full recursor, its value at bottom must fail membership at N under each such policy, taking w to be that constructor at bottom.
2. For **this** C, w fails membership under every such policy. Typing gives membership in the unrestricted interpretation.

For 1, ask of the identity argument y of the full step that for each x in S there exists i in I with (y x)[i] inspect showing ground. This is a finite positive observation. The actual identity passes. A map into N passing the observation rules out every x in S in its domain candidate. Indeed, test its image at the witnessed i with the candidate containing only bottom and the legal handler inspect. Its result must be bottom. Hence the domain contains w. If w passed, rigidity of N would give substitution as in #72. The [observation criterion](../formal/FrontierResearch/Joins/Criterion.lean) then forces an accessible result equal to its own one-node extension, a contradiction. See `Live.necessary`.

## Why the second conclusion holds

Use the candidate E of values below a tower of finite height from [#71](open-queries.md#the-test). E contains bottom and is closed under finite unions and forming a node. No member shows ground or contains its own one-node extension. Write ≤ for inclusion of tokens. Choose the following semantic operations.

    k*[X] y p = node(y w) if X is N and y x shows ground for every x in S,
                 ⊥        otherwise
    l* r t    = r[R] ⊥ ∪ t k*
    h* q      = ⋃{ q[i] id id ⊥ | i in I } ∪ q[R] id id l*.

As before, k* passes K at E. A successful test rules out each sample in the chosen candidate at N because y maps that candidate to E. This forces w into it. Therefore node(y w) passes. The operation l* tests its first input at R and bottom and its second at k*. The operation h* tests q with E at all the specified types. This works since none is N. Both operations pass by closure under finite union. [Screen.lean](../formal/FrontierResearch/LivePackage/Screen.lean) and [Scanner.lean](../formal/FrontierResearch/LivePackage/Scanner.lean) allow any policy unrestricted at the other closed types and satisfying this requirement at N.

The new fact is **h* contains inspect** pointwise. Its R branch uses l*, which contains bottom. More importantly, in a request at any tag i with a=b=id, carry returns its whole argument and the handler in the request is h* itself. [Transport.lean](../formal/FrontierResearch/LivePackage/Transport.lean) proves this on closed semantic arguments by four applications of the model's η law. This calculation is in the model. It does not equate the type variables D and A in System F.

Put z = w[R] h*. In the R branch with f=g=id and l=l*, write j* for the actual argument to k*[N]. Then

    j* n = h* (request n) ∪ n[R] h*.

For each x in S, choose a witnessing i. The i branch in the first summand contains x[i] h*, hence x[i] inspect by monotonicity. Thus j* x shows ground. The second summand gives z ≤ j* w. These statements use **one and the same map**. Now k* succeeds, giving node(z) ≤ node(j* w) ≤ z. Yet if w passed N, z would belong to E. This proves 2. See [AtMap.lean](../formal/FrontierResearch/LivePackage/AtMap.lean) and [Failure.lean](../formal/FrontierResearch/LivePackage/Failure.lean).

## Example and boundary

Take the old pulse at ∀Z.Z and the active probe at ∀Z.Z→Z together. The first already shows ground at bottom so also at inspect. The second shows ground at inspect by [#72](../formal/FrontierResearch/HandlerProbes/Listen.lean). This mixed list satisfies the hypotheses. Each original policy separately is covered by `Live.bothLists`. Increasing the number of samples of this form cannot repair the argument.

The semantic consumers may depend on the samples. C is fixed in advance. No term is claimed for a consumer that takes unions. A rule requiring sequential evaluation would need a new interpretation and a proof of soundness for the full open equation. A restriction to arbitrary tests on the identity also needs more work. The result above covers samples detectable by the particular handler inspect. It leaves different observations and the actual existence of a recursor open.
