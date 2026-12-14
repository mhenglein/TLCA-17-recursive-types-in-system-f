# All selected answers still miss a fresh answer

14 December 2026 · 17-AV · [Issue 90](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/90) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/55bc118012fd8e01bcfcec2f964762b367ea6a41)

**Theorem.** Fix any System F type T. Add a fresh answer type Y. Let B be a type with a distinguished variable X fresh for T,Y and the term context. Write B[T] for capture-avoiding substitution of T for X. Define

    Sel(B) = ∀X.B→X.

Take variables x:T and p:B[T] and any further term context Γ. For every term m of type (Sel(B)→Y)→Y in this context and a fresh variable h:T→Y,

    m (λu:Sel(B). h (u[T] p)) ≠βη h x.

The term m may use x, p, any number of selected answers and any variables in Γ. B may mention Y, and requires no positivity assumption. The theorem keeps T independent of Y. It supplies h only through the displayed function of u. [Lean proof](../formal/FrontierResearch/SelectedAnswers/Recovery.lean) · [Typing of both sides](../formal/FrontierResearch/SelectedAnswers/Typing.lean)

For B = P X = ∀Z.Z→X this rules out reconstructing h from all the answers in the [selected-child rule](selected-calls.md) for arbitrary h. If one could reconstruct the function, applying it to x would give the forbidden equation. A particular recursive function can have additional structure. The theorem does not rule out a program exploiting that structure.

## Proof

Use the [one-tag interpretation](selected-calls.md#why-no-selector-can-choose-a-fresh-variable). All types have tag zero. Assign the total predicate at the original type variables and {⊥} at Y. Since T precedes Y, [weakening](../formal/FrontierResearch/Tags/Typing.lean) preserves its predicate. Choose the nonbottom [point of T](../formal/FrontierResearch/SelectedCalls/Fresh.lean) for x and ⊥ for p and all other variables in Γ. These are closed, passing graph values.

Give h the identity graph. This graph is closed. It need not pass the arrow test T→Y. We use the typing lemma only on m, before introducing h.

Let u be any closed graph passing Sel(B). In the universal clause test at tag zero with predicate {⊥} for X. The input ⊥ passes at B for this choice, as it does at every type. Thus u applied to the code of T and the value of p gives ⊥. Applying the identity graph gives ⊥ again. The actual function λu:Sel(B). h (u[T] p) therefore passes at Sel(B)→Y. This argument quantifies over all passing graph inputs without counting how often m may use its argument.

By typing, m maps that function to ⊥. Weakening m across h leaves its graph unchanged. But h x is the original nonbottom point. Soundness of βη conversion in closed graph environments gives the contradiction. In particular, using a nonpassing h is sound here. [Conversion soundness](../formal/FrontierResearch/Tags/Conversion.lean) does not require a typing judgment on the environment.

## Checks and exact limit

With T a free type Z and B = P X, let Δ[X] q = q[P X] q. Set m = λr:Sel(B)→Y. r Δ. On the selected answers m returns h (p[P T] p). The [controls](../formal/FrontierResearch/SelectedAnswers/Controls.lean) verify this conversion and failure at h x in the same open context.

Two changes remove the obstruction. If p is the constant reader at x, that same program gives h x. If h is in scope when forming m, the program λr:Sel(B)→Y. h x also succeeds. Similarly, for a fixed known closed h of the required type, an adapter can use its definition directly. No conclusion follows about a different source of children, a fixed recursor, or all possible representations of recursive types.
