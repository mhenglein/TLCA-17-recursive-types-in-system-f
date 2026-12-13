# Counting bound variables in a retraction

13 December 2026 · [A033](../research/approaches/A033.md) · [C027](../research/claims/C027.md) · [Theorem 21](../output/pdf/one-test.pdf#page=33)

## Reading of the source

Laurent Régnier and Paweł Urzyczyn, [Retractions of Types with Many Atoms](https://arxiv.org/abs/cs/0212005). The [TLCA statement](https://tlca.di.unito.it/opltlca/problem17.pdf) cites 2001. The arXiv copy is v1 of 5 December 2002, corrected September 2002. I rechecked the PDF page images at pp. 13 and 15 and the text on pp. 1–5, 13–15. SHA-256 `bb9e0ff09b970791502f5a258684775ff3c8437179cca6e04a946001cd4ed745`.

- [Pages 1–3](https://arxiv.org/pdf/cs/0212005#page=1) distinguish a retraction with auxiliary assumptions from an embedding by combinators. [Page 5](https://arxiv.org/pdf/cs/0212005#page=5) gives an equivalent test with a coder in the context of x and a decoder independent of x. Apply our closed encoder to x for the open coder. Our equation works on this variable in pure Church-style System F.
- [Page 3](https://arxiv.org/pdf/cs/0212005#page=3) gives the depth obstruction for β alone. The recovery in Theorem 21 uses both term and type η. No claim about a β-only counterexample follows.
- [Section 5, pp. 14–15](https://arxiv.org/pdf/cs/0212005#page=14) sketches free-variable inclusion in Proposition 5.3. The **unnumbered** paragraph immediately after it says “there is always an injection from bound variables of ρ to bound variables of τ”. It follows the discussion of a closed source. We read this in the direction ρ a retract of τ. We count binding sites of type variables, renamed apart. This reading is invariant under renaming. Counting written names without separating scopes would not be. The [pure isomorphism rules](isomorphism.md) also preserve the total number of such sites.
- At R = ∀X.X→X the source in Theorem 21 can have arbitrarily many distinct, used binders on its result path. The target is fixed, closed, and has five quantifiers. Even counting occurrences of bound type variables as leaves gives an unbounded source and a fixed target. The example addresses both literal counts. It makes no assertion about an injection into a dynamic set of *uses* of target binders in a reduction.
- The source does not state an injection as a theorem. Proposition 5.3 concerns free variables. Both types here are closed. The result leaves Conjectures 1.1, 5.4 and 5.5 open. They concern embeddings in both directions, mutual retractions with environments, and reversing a particular self-retraction. The [discussion in Problem 21](https://tlca.di.unito.it/opltlca/problem21.pdf) concerns mutual retractions.

## A shorter failure already implicit in Example 5.1

The [printed example on p. 13](https://arxiv.org/pdf/cs/0212005#page=13) takes a simple ξ and refutes bounds on rank and number of nodes. Its displayed computation still works for polymorphic ξ. Keep free type parameters a,b,c, or replace them by closed types, and choose X fresh. Write

```text
A = ((ξ → ξ → c) → b) → a
B = ∀X. ((X → X → c) → b) → (X → ξ) → a
```

Use their coder on x:A, supplying x an argument which turns a binary function on ξ into one on X by precomposing both inputs with the map X→ξ. The decoder at y:B is λk.y[ξ] k id. On the composite the two identities disappear, leaving λk.x (λq.k (λu v.q u v)). Term η returns x. This does not depend on the internal form of ξ. In a closed example set a,b,c to I and ξ = ∀Y.∀Z.Y→Z→Y. Counting binders, A has 2·2+3 = 7, while B has 1+2+3 = 6. The two occurrences of ξ in A are distinct subtrees even when written with the same abbreviation.

Replacing their fixed simple ξ by this smaller polymorphic ξ is a generalization of the displayed calculation. There is also a literal substitution instance. Replace every free atom of the printed example by I. Their ξ then contains four copies of I. Hence A has 2·4+3 = 11 binders and B has 1+4+3 = 8. Both observations are paper calculations on the authors' construction. The printed example does not itself count polymorphic binders in ξ. The [separate Lean proof](../formal/FrontierResearch/Packing/Split.lean) fixes a single target for all lengths and puts all the growing binders on the source result path. It uses a sequence of applications as in [C021](../research/claims/C021.md) with a weaker numeral test. The [earlier finite-word experiment](../notes/prefix.md) only compared observations. Here the equation itself holds on an open variable.

## Discovery limits

On 13 December 2026 searches for “injection from bound variables”, the paper title with “counterexample”, “polymorphic retractions”, System F, TLCA 17 and recent preprints returned the original paper, the TLCA pages, the historical [OpenTCS entry](https://opentcs.cc/problems/recursive-types-in-system-f/), work on different calculi and [the prior isomorphism literature](isomorphism.md). An additional arXiv literature search on polymorphic type retractions, System F and Mendler returned the original problem area, the isomorphism paper, PCF and intersection-type work and Cedille encodings. These searches did not verify priority or an unrestricted solution. The unnumbered observation and the fixed-target result should be judged on their formulas. No novelty is claimed.
