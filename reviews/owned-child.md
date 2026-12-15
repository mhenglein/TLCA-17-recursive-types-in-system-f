# Review of the owned-domain test

15 December 2026 · [Issue 120](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/120) · [Exact scope](../research/claims/C155.md) · [Tests](../results/owned-child.md)

A separate read-only AI reviewer checked the [released guide](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a634574ae5b5da77e3a46f34c4a0f6419c70485f/paper/current-results.tex) against [the original transfer proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3c7a76bc3d51a38e2263021545618c7106e53242). The reviewer identified a missing step in inferring this corollary from the old `Written.inside` rule. In H(S) and N(S), S is a codomain inside a domain. A proof about children alone would skip it. A leading universal can also change binder positions.

After inspecting the supplementary Lean source, the reviewer found that [the prefix lemmas](../proof/guide/Subformula.lean#L20-L90) discharge precisely that obligation. They checked the two lifts under N, the reduction of D(S) to F(N(S)), the four uses of the same closed S, and the direction of recovery. The reader P(S) is ∀B.B→S. The reviewer's first summary mistakenly printed Z(S) for P(S) in one sentence. The [control](../proof/guide/Subformula.lean#L170-L203), original definition and [definitional equality test](../results/owned-child.md#comparing-the-types-to-the-earlier-library) all use P(S). The reviewer rechecked both types, corrected their notation and confirmed the conclusions, then independently checked the ordinary N step below. The reviewer did no build.

## From a full law to a split

The [new theorem](../proof/guide/Subformula.lean#L149-L160) concerns closed typed maps and a free input. Using a full recursive law requires a second implication. The earlier Lean development supplies it for [H](../formal/FrontierResearch/CarrierAmplification/Full.lean#L84-L87), [F](../formal/FrontierResearch/NestedChoices/Body.lean#L80-L83) and [D](../formal/FrontierResearch/PackageDepth/Equation.lean#L71-L75). For D, `closed` identifies the twice-lifted package and the closed box. The alternative N step below is an ordinary argument. These deductions are separate from the standalone audit of the four recovery statements.

For N(S) = ∀Y.(∀B.(B→S)→H(B)→Y)→Y, take result N(S). The step ignores the recursive argument. On j : X→S and q : N(X) it returns

```text
ΛY. λk:∀B.(B→S)→H(B)→Y.
  q[Y] (ΛB. λa:B→X. λh:H(B). k[B] (λb:B. j (a b)) h)
```

The argument to k[B] has type B→S. Thus the value passed to q[Y] accepts B→X and H(B) at every B. At X=S and j the identity, β followed by term η contracts the composed function to a. Then remove h and a by η, then B, k and Y in turn by their respective η rules. All the removed variables are fresh. The result is q. The open law would therefore recover its input through the carrier, contradicting C155.

Neither this reasoning nor a split alone implements the recursive equation. The full law for P at an arbitrary carrier remains a different question.

## Reader check of the guide

The independent reader compared the revised guide with [the 14 December source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a634574ae5b5da77e3a46f34c4a0f6419c70485f/paper/current-results.tex), checked the types of the four actions and accepted the βη identity calculation, including N. They asked what “composition contracts to a” meant. In the H and N handlers it is the inner composite j ∘ a that contracts to a at the identity. The whole expression G(id) q contracts to q. The final [§4](../paper/current-results.tex) distinguishes the two expressions, makes the closed-program quantifier explicit and distinguishes the separate proofs for H, F and D from the ordinary proof for N. The older examples in §2 mark the limits of their original methods. The later obstruction at these same types is new to this guide.
