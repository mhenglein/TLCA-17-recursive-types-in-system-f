# Mendler's 1987 formulation

13 December 2026 · [issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) · thesis check by 17-A2

15–16 December 2026 · [printed source check](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1#issuecomment-7753846552) · 17-LICS

## The printed rule at LICS 1987

**The test in the proof is an instance of the printed rule.** N. P. Mendler, [*Recursive Types and Type Constraints in Second-Order Lambda Calculus*](https://lics.siglog.org/1987/Mendler-RecursiveTypesandTy.html), LICS 1987, pp. 30–36. I read the [printed spread, pp. 30–31](https://archive.org/details/logicincomputers0000unse_n4m6/page/30/mode/2up), on 15 December 2026. Page 30 identifies the article and separates recursive types from the later treatment of type constraints. Page 31 gives the rules we use.

| Printed p. 31 | Consequence for the proof |
| --- | --- |
| §2.1, left column | For each free occurrence of X count the arrows whose domain contains it. The count must be even. In `Z(X) = ∀A.(X → A) → A`, one domain is `X → A` and the other is `X`. [Lean checks both positivity and failure of strict positivity](../proof/Target.lean#L32-L35). |
| Figure 1, right column | For μ = μX.F(X) the constructor takes F(μ) to μ. At result type Y the step receives, in order, a map X → μ, a map X → Y and an input of type F(X). Y is distinct from X and fresh for F. The [recursor type](../proof/Foundation.lean#L75-L81) retains both maps. |
| Reductions 1–4 | The calculus has term and type β and η. The η rules require freshness. In Lean the shifts of free indices keep the new index 0 fresh. [Conversion in Lean](../proof/SystemF.lean#L112-L125) permits these rules even with untyped intermediate terms. The endpoints are [typed separately](../proof/RuleTyping.lean#L20-L25). |
| Reduction 5 | In current notation, `R[B] a (in b) → a[μ] (λx:μ.x) (R[B] a) b`. Figure 1 types variables directly. Rule 5 places no closedness or value condition on a or b. [The expanded theorem](../proof/Printed.lean#L17-L27) uses B = Y, a = g and b = p. Its [identity](../proof/Foundation.lean#L6) applied to the carrier contracts to the printed identity by one type β step. |

**Why this suffices for [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf).** A definition by System F operators that preserves the existing syntax and computation has to implement this one least fixed point. Write S for its representation. The closed source type μX.Z(X) forces the constructor type Z(S) → S.

Set B = Z(S). The [step](../proof/Source.lean#L8-L19) sends q of type Z(X) to `ΛA.λf:S→A. q[A] (λx:X. f (j x))`, using the first map j and ignoring the recursive call. At X = S and j = identity, β steps followed by two term η steps and one type η step [recover the input](../proof/Source.lean#L52-L58). This would give a [forbidden left inverse](../proof/Ambient.lean#L69-L71) for an arbitrary input. The choice of S and both programs can depend on the body. No rule for ν or extra equation on types is needed.

### Two meanings of a closed test

For closed S and closed operators, even preserving conversion between **closed terms** is enough if the definition respects binders and applications. Enclose each side in `ΛY.λg.λp.` with the indicated types. The source terms are convertible by rule 5 under the binders. Instantiate the translated functions at Z(S), apply them to the step and then to a fresh p. Ordinary β steps give the same impossible recovery. The [literal check](../supplements/lics1987/LICS1987.lean#L40-L103) types both abstractions. It first compares the open rule with the published theorem. It then proves the bound version directly from the retraction obstruction.

Testing only on closed **input values** can miss the equation entirely. For this Z, if there is a closed R of the required type at a closed S, there cannot be a closed p of type Z(S). To see this, take O = ∀A.A and use the step that sends j, r and q to `q[O] r`. At result O, this makes R give a map S → O. Applying p at O to this map would give a closed term of O. This is impossible. The [typing check](../supplements/lics1987/OnlyData.lean#L67-L110) proves the contradiction by interpreting types as propositions. It assumes no program equation.

The [control](../supplements/lics1987/LICS1987.lean#L105-L126) gives actual closed operators at S = O with the right types. Their bound terms still fail conversion.

Run `python3.12 -I supplements/lics1987/check.py` from the repository root with Lean 4.33.1. This [separate check](../supplements/lics1987/check.py) verifies the pinned sources, compiles the two tests and their imports, checks twelve exact axiom lists and runs a fresh kernel replay. The non-conversion test uses the existing [retraction theorem](../proof/Ambient.lean#L69-L71). Both tests are outside the tagged proof and do not establish the historical interpretation by themselves.

### What the submitter's paper requires

The [1999 manuscript](https://github.com/mietek/et-lang/blob/e43a5a8f8e4a242319d9dc3f3a62d19bbcb863cb/doc/pdf/splawski-1999.pdf), coauthored by Paweł Urzyczyn, describes the operators and preservation of reductions on pp. 1–3. Section 2.5, pp. 4–5, repeats the recursor and its computation. Section 5 tests an embedding at a fresh variable. The [separate example about System T on p. 2](icfp99.md) illustrates a limitation of one translation on integers. The [one-page problem](https://tlca.di.unito.it/opltlca/problem17.pdf) does not specify how to classify translations that change System F itself. The [source comparison](word-transfer.md) states the exact scope.

The direction matters. After Proposition 1 on p. 2, Spławski and Urzyczyn already embed S into Z(S). They send x to `ΛA.λf:S→A. f x` and recover x by applying the result to S and the identity. Rule 5 would require an embedding of **Z(S) into S**, even allowing different maps. The [Lean example](../proof/Printed.lean#L101-L108) tests both directions at a concrete inhabited type. The strictly positive reader in the [later retraction proposal](https://arxiv.org/pdf/cs/0212005#page=3) is a separate suggested test.

**Provenance.** I used the Internet Archive reader for [IEEE proceedings ISBN 0-8186-0793-9](https://openlibrary.org/books/OL11389131M). If the spread opens on the cover, use *Search inside* for `Mendler` and choose printed page 30 (reader 43 of 387). I checked the formulae visually. The preview restricted the next spread. This is a direct check of the definitions on p. 31, with no claim to have read pp. 32–36 or obtained a full PDF. No page images are included.

## An earlier check on the least fixed point

N. P. Mendler, [*First- and Second-Order Lambda Calculi with Recursive Types*](https://ecommons.cornell.edu/entities/publication/62403566-5172-4ad2-bcbd-3b8e353bbeea), Cornell TR 86-764, July 1986. In [§4.1, printed p. 20](https://ecommons.cornell.edu/server/api/core/bitstreams/7a9de84a-867e-4cc6-8e2c-00f67a947eb0/content#page=22), the two polarity tests exchange roles on the domain of an arrow. Z passes after two exchanges. Section 4.2.3, rule 5 on p. 21, and Figure 4 on p. 22 give the same least-fixed-point computation and operator types. This earlier report checks the μ rule independently of the conference preview. Its second-order section does not supply the ν comparison. Scan SHA-256 `91a8422c8e1296b485dc4578af97ccccd4d38b053a0df87d7f56662ceccf4a3d`.

## Thesis comparison

Paul Francis Mendler, [Inductive Definition in Type Theory](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf), Cornell University PhD thesis, report 87-870, September 1987. The cover uses this name. The [LICS record](https://lics.siglog.org/1987/Mendler-RecursiveTypesandTy.html) lists the related proceedings paper separately. The findings below come from visual inspection of the thesis scan, SHA-256 `c0ec9e1d8caa8bbe101dee706bfd51c7d6210e6f760346ab9c6cdb43bfda68ca`.

### Which operators are allowed?

[Chapter 3, printed p. 24](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=38) separates the treatment of least and greatest fixed points from equational constraints on types. [Section 3.1.1, pp. 26-27](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=40) builds types from variables, arrows, universal types and the two fixed-point binders. It uses Δ for ∀. Both μX.A and νX.A require **positive** occurrences of X. Count arrow domains on the path to each free occurrence in A. The count must always be even. Binding and renaming matter. This admits nesting and does not require strict positivity. The examples of sums, products and existential quantifiers use second-order encodings.

Although the section heading uses “inductive”, the rules include the map from the abstract type to the recursive carrier. This is the extra input relevant to [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf). An iterator that receives only the recursive results does not by itself supply the displayed rule.

### What is computed?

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

The thesis and the conference printing agree on the rules used here. The [1999 source check](icfp99.md) covers the operator translations and their limits.
