# Mendler's 1987 formulation

13 December 2026 · [issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) · source check by 17-A2

Paul Francis Mendler, [Inductive Definition in Type Theory](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf), Cornell University PhD thesis, report 87-870, September 1987. The cover uses this name. The [LICS record](https://lics.siglog.org/1987/Mendler-RecursiveTypesandTy.html) lists the related proceedings paper separately. The findings below come from visual inspection of the thesis scan, SHA-256 `c0ec9e1d8caa8bbe101dee706bfd51c7d6210e6f760346ab9c6cdb43bfda68ca`.

## Which operators are allowed?

[Chapter 3, printed p. 24](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=38) separates the treatment of least and greatest fixed points from equational constraints on types. [Section 3.1.1, pp. 26-27](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=40) builds types from variables, arrows, universal types and the two fixed-point binders. It uses Δ for ∀. Both μX.A and νX.A require **positive** occurrences of X. Count arrow domains on the path to each free occurrence in A. The count must always be even. Binding and renaming matter. This admits nesting and does not require strict positivity. The examples of sums, products and existential quantifiers use second-order encodings.

Although the section heading uses “inductive”, the rules include the map from the abstract type to the recursive carrier. This is the extra input relevant to [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf). An iterator that receives only the recursive results does not by itself supply the displayed rule.

## What is computed?

[Figure 3.1 on printed p. 28](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=42) gives constants for each μ = μX.A and ν = νX.A. In current notation write A(U) for capture-avoiding substitution of U for X, and take Y distinct from X and fresh for A.

```text
in  : A(μ) → μ
R   : ∀Y. (∀X. (X → μ) → (X → Y) → A(X) → Y) → μ → Y
out : ν → A(ν)
Ω   : ∀Y. (∀X. (ν → X) → (Y → X) → Y → A(X)) → Y → ν
```

Type application admits a type expression. Type abstraction requires the bound type variable to be absent from the types of the body's free term variables. [Printed p. 27, reductions 1-6](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=41) gives both β rules, both η rules with freshness and the following computations. They do not require the arguments to be closed.

```text
R[B] a (in b)  → a[μ] id_μ (R[B] a) b
out (Ω[B] a b) → a[ν] id_ν (Ω[B] a) b
```

At A(X) = ∀B. B → X, the first rule is exactly the source of the [step type](../formal/FrontierResearch/Mendler.lean) and [open rule](../formal/FrontierResearch/Algebra/Law.lean). The latter uses a fresh result variable and term variables for a and b. The [typing check](../formal/FrontierResearch/Algebra/Typing.lean) covers both terms in this context. The proof uses only the least fixed point and agrees with [Geuvers, Definition 5.3](geuvers.md).

This verifies the source rule in a first-author text from 1987. It does not verify the full LICS paper or define the later notion of a compositional interpretation. A [later direct check of the 1999 text](icfp99.md) gives the operator translations and their limits.
