# A joint reader and iterator still fails full recursion

13 December 2026 · [#69](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/69) · [Probes.lean](../formal/FrontierResearch/SharedIteration/Probes.lean)

**Theorem.** Use the exact closed type N and constructor C of [the shared iterator](shared-iteration.md). Write F X = Bool→X. The open reader and iteration equations hold for this same C. There are closed terms of the full recursor type, but none satisfy the full open equation with C.

    R : ∀Y.(∀X.(X→N)→(X→Y)→F X→Y)→N→Y
    R[Y] s (C p) =βη s[N] id_N (R[Y] s) p

Here Y, s and p are fresh. For a positive typing control take

    R₀[Y] s n = I[Y] (ΛX.λr:X→Y.λq:F X.r (q true)) n.

This ignores s. The equation fails even when a proposed R uses s freely. The formal theorem `sameStart` also permits a replacement c with the same denotation at bottom in the particular model below.

## Proof

The [two probes of #67](boolean-pairing-head.md) test the identity map. Here the constructor uses a different continuation. Its crucial part is

    λk:K B.k[N] (λn:N.g (n[A] h)) p,
    K B = ∀X.(X→B)→F X→B.

In particular, g need not send bottom to bottom. We check that this entire field passes, including g and the actual p. Then we apply the two tests at the full rule.

1. In the structural type code model, let u and v be the [probes](../formal/FrontierResearch/BooleanPairing/Head/Probe.lean) for ∀Z.Z and ∀Z.Z→Z. A probe gives bottom when applied to any other type code. At its own code the result applied to bottom has a ground signal. These are semantic values, with no assumption of definability.
2. Fix w. At N admit only candidates containing w, u or v. Keep the Boolean selector policy. In this model a candidate always contains bottom. Every value passing N lacks both ground signals. Indeed at either probe type, we can test N at the bottom-only candidate with the bottom handler. Thus if a map into N preserves both signals on their respective inputs, its admitted domain candidate at N must contain w. Otherwise it contains a probe which it must send to a passing value, a contradiction.
3. Take p to be bottom and test C p at arbitrary allowed A, h and then B, f, g and l as in the constructor. The reader field passes since its head uses p b, hence gives bottom. In the other field choose a probe i whose type differs from A. The two-element candidate consisting of bottom and i is admitted at N. For **both** its inputs n, the expression n[A] h gives bottom. Thus g (n[A] h) passes B because g takes passing A-values to passing B-values. The argument p passes Bool→X for this candidate for X. We can now test k at the literal N and this candidate. The remaining applications of l, f and h pass by their assigned predicates. This proves admission of C at bottom for every w.
4. Put w = C applied to bottom. To handle arbitrary type instances, [selector repair](../formal/FrontierResearch/BooleanPairing/Head/Policy.lean) is needed again for N. When a selector test at N requires a candidate q, test with q enlarged separately by u and by v. The results lie in the intersection, which is q since the probes differ. The Boolean selector is the only closed proper subtree needed at N. The checked coverage and proper subtree lemma transfer membership of w for compound instances yielding N. A variable uses its assigned candidate. Thus typing of any proposed R is sound for this policy, including impredicative instances.
5. Use the [observation criterion](../formal/FrontierResearch/Joins/Criterion.lean). Its semantic step returns bottom unless the tag is N and the first map preserves both signals. On success it calls the second map at w and adds one node. Step 2 makes this call legal. Typing puts the answer at w in the predicate of accessible trees. In the open equation the first map is the identity and the tag is N. The equation would make the answer equal its own one-node extension, impossible for an accessible tree.

The implication uses model soundness for syntactic βη. It never infers conversion from a model equality. The additional case of `sameStart` follows by replacing the semantic input w in step 3. The criterion uses the proposed equation for c itself in step 5.

## Consequence and limit

The stages of this very constructor have no common passing bound in the models of [#68](shared-iteration.md#the-actual-stages). The argument here instead tests the first map at two different types. It does not assume any bound on diagonal stages. Nor does it classify other constructors at N. The next question is whether the two tests can be extended to a constructor whose continuation observes several types chosen using the child.
