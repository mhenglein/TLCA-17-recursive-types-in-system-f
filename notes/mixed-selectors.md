# The identity and the two-input selector at both signs

13 December 2026 · session 17-mixed-selectors · [issue 52](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/52)

**The same carrier can contain both I and K at either sign.** Under the following two conditions no pair of closed System F programs can satisfy the [full open Mendler rule](../research/claims/C031.md).

1. N is a finite closed type. Every proper subtree closed as a detached type is I = ∀Z.Z→Z or K = ∀Z.Z→Z→Z. Repetitions are allowed. The test uses syntactic equality up to binder names.
2. Each negative universal in N is safe. Count from a positive root, reversing at arrow domains. At ∀X.U follow arrow results and quantifier bodies in U. In every arrow domain on that path, all occurrences bound by this ∀X must be positive relative to that domain. Absence is allowed.

For any source body F(X) in System F the excluded combination is

```text
c : F(N) → N
r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
r[Y] g (c p) =βη g[N] id_N (r[Y] g) p
```

Y, g and p stay open. The actual identity and the recursive map both occur. Instantiation may use any well-scoped type. [MixedSelectors.noRule](../formal/FrontierResearch/MixedSelectors/Law.lean) permits even a separate input type for c and a step body under X,Y. It refutes raw conversion with term and type β and η under the two typing hypotheses. See the [source comparison](../sources/components.md).

This answers the [question left by the single K proof](selector-unions.md). We need both literal interpretations at once. Reusing the two old predicates fails at **each** literal. The proof couples the two equations and recovers partial observations even when no type key is visible.

## Two mixed carriers

Write P(U) = ∀B.B→U, with B fresh. Arrows associate to the right.

```text
T(A) = I → K → (I → K → A → A) → A
N    = ∀A.((P(T(A)) → A) → A)
M    = ∀A.((P(T(A)) → A) → A → A)
```

In both carriers, the first I and K are negative and the second I and K are positive. Every larger subtree around a selector, short of the root, still uses an outer variable. Each negative selector is safe, since the domains are Z. For either carrier D, the two `signs` theorems prove, for every test S,

```text
covers S + D  ↔  S − I  ∧  S − K  ∧  S + I  ∧  S + K.
```

Thus neither example passes any positive list or any single-type test, including [C039](../research/claims/C039.md) and [K alone](selector-unions.md). Both also fail the bare test. The positive P binds B and ends at A, outside [C008](../research/claims/C008.md). A positive selector returns its own bound variable, outside the body grammars of [C013](../research/claims/C013.md) and [C020](../research/claims/C020.md). These are direct Lean checks of the earlier hypotheses.

The following additional comparisons are by inspection. The argument inside P has three inputs, the last depending on A, outside [C014](../research/claims/C014.md). The handler starts with an arrow, unlike the quantified handler in [C033](../research/claims/C033.md) through [C037](../research/claims/C037.md) and [issue 48](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9ab9bb573cb9503bed5710848ceddc6aeda2771d/notes/negchoices.md). For the option body below, [C022](../research/claims/C022.md) uses the same restricted body grammar as C013. In [C023](../research/claims/C023.md) P would be negative inside the first spine domain. [C024](../research/claims/C024.md) requires a closed callback argument, whereas P(T(A)) depends on A.

### An inhabitant of M and both programs

Use the [positive option type](../formal/FrontierResearch/Scott/Rule.lean) G(X) = ∀Z.Z→(X→Z)→Z. X lies under two arrow domains. Write `zero_X = ΛZ.λz:Z.λu:X→Z.z` and `some_X x = ΛZ.λz:Z.λu:X→Z.u x`. The following terms have types M, G(M)→M and the full recursor type for M and G, respectively. The step g has exactly the type above with N = M and F = G.

```text
seed = ΛA.λh:P(T(A))→A.λa:A.
         h (ΛB.λb:B.λi:I.λk:K.λu:I→K→A→A. u i k a)
c    = λp:G(M). p[M] seed (λm:M.m)
r    = ΛY.λg.λm:M. g[Y] (λ_:Y.m) (λy:Y.y) zero_Y
```

The constructor returns seed on zero and returns m on some m, even for an open m. In the expression for zero_Y the fresh binder Z makes Y the variable at index 1. [Inhabited](../formal/FrontierResearch/MixedSelectors/Inhabited.lean) checks both conversions and all three typings. Its exclusion theorem quantifies over **every** typed pair for G at M.

### Both programs for X and P(X)

At N take id = ΛZ.λx:Z.x and first = ΛZ.λx:Z.λy:Z.x. For X take c = λn:N.n. For P(X) take c = λp:P(N).p[I] id. In each case use the reader with the corresponding step type.

```text
reader[Y] g n = n[Y] (λp:P(T(Y)). p[I] id id first (λi:I.λk:K.λy:Y.y))
```

The first id supplies the B input of P. The second id supplies the I input of T(Y). The reader ignores g. [Control](../formal/FrontierResearch/MixedSelectors/Control.lean) checks all four typings and rules out the law for all pairs. N is false under every propositional assignment. This is necessary for a recursor for P(X) by [C011](../research/claims/C011.md), which rules out a closed inhabitant of N itself. M above supplies the separate test with an inhabited carrier.

## Why the single-type solutions cannot just be combined

A [semantic value](../formal/FrontierResearch/Model.lean) is a set of tokens ordered by inclusion. A closed value contains everything entailed by any of its tokens. Bottom ⊥ is empty. A candidate is any predicate on values containing ⊥. A policy specifies the allowed candidates at each closed type tag. Write f[t] for semantic application to the [structural code](../formal/FrontierResearch/Diagonal/Code.lean) of t.

Try requiring the [old I predicate](proper-subtree.md) at I and the [old K predicate](selector-unions.md) at K, leaving other tags unrestricted. At literal I use a closed semantic value that ignores its argument and returns the first projection at K, and ⊥ at all other exact tags. At literal K ignore both arguments and return polymorphic identity at I, and ⊥ at other exact tags. A single positive key test implements each value. Identity and the first projection pass at their respective types under every policy. Hence each witness passes its literal under the combined policy.

Each old predicate, however, allowed the candidate {⊥} at the other tag. Testing bottom arguments there rejects the corresponding witness, since the return is nonempty. So neither literal interpretation is admitted by that policy. [Boundary.gap, literalFailure and substitutionFailure](../formal/FrontierResearch/MixedSelectors/Boundary.lean) check this failure of candidate admission. The witnesses are semantic. The ordinary syntactic substitution identity is unaffected.

## The joint equations

Index two families of predicates A and B by I and K. Define Φ(A,B) by testing the value f in coordinate s as follows. Use one argument for s = I, two for s = K. Only test closed arguments.

- At every closed type t other than I or K, require the output to equal ⊥ or one of the arguments. This is exactly preservation of every candidate at t. For necessity take the candidate consisting of ⊥ and the arguments. For sufficiency any candidate containing the arguments contains all possible outputs.
- At each j in {I,K}, require arguments in Aⱼ to give an output in Bⱼ.

Thus s sets the arity and j chooses the predicates. In particular we test a unary value at K and a binary value at I. Lean shares a pair of test inputs x,y. In the unary case the second is ignored. Taking y = x recovers exactly the unary condition.

Call a predicate stable if it contains ⊥ and is closed under unions of increasing sequences indexed by natural numbers. Inclusion of families is pointwise. Φ reverses inclusion in A and preserves it in B. If B is stable coordinatewise, so is Φ(A,B). At fixed inputs, application commutes with unions in function position, since each output token needs one function token. Use stability of Bⱼ at the two restricted tags. At every other tag the increasing outputs lie in a fixed finite set. Pick an index for each distinct output reached. At the maximum of those indices the union is already reached.

[Bounds](../formal/FrontierResearch/MixedSelectors/Bounds.lean) takes all pairs (A,B) with A stable, Φ(B,A) ⊆ A and B ⊆ Φ(A,B). Take the intersection L of their first coordinates and the union U of their second coordinates. L is stable by intersection. For each pair, Φ(U,L) ⊆ Φ(B,A) ⊆ A and B ⊆ Φ(A,B) ⊆ Φ(L,U). So (L,U) is a pair. Applying variance again makes (Φ(U,L), Φ(L,U)) a pair. Extremality now gives

```text
L = Φ(U,L)              U = Φ(L,U).
```

Let C be the intersection of all stable supersets of U, coordinatewise. Then Φ(C,L) ⊆ L. Also Φ(L,C) is stable and contains U. Thus C ⊆ Φ(L,C), so (L,C) is a pair. This forces C ⊆ U and proves stability of U. Swapping now gives a pair (U,L), hence L ⊆ U. We still need equality on closed values.

## Approximating both possibilities at a partial tag

For each natural n and slot s we construct a cut dₙ,ₛ on values. At depth zero return the greatest value H if the input contains ground, otherwise ⊥. For a closed input this is below the input, since ground entails every token.

Use semantic abstraction and application. [Arrows](../formal/FrontierResearch/MixedSelectors/Arrows.lean) defines

```text
W(g,h)(f) = λx. h(f(g x))
A_I(g)    = W(g,g)
A_K(g)    = W(g,W(g,g)).
```

To form dₙ₊₁,ₛ(f), abstract over a raw tag t. Put h = f t and rⱼ = Aₛ(dₙ,ⱼ)(h) for j in {I,K}. Return the union of

- h whenever t contains a key for some type other than I and K,
- rⱼ for each visible key of j,
- `r_I ∩ r_K` unconditionally.

This is a union of token sets at **function type**, before applying any term arguments. A raw tag may expose several keys or none. Every successful test uses only finite positive evidence. A key uses one token. An intersection takes the union of two finite sets of requirements. Application reads one function token and a finite list of argument tokens. Under abstraction each requested token fixes a finite domain list, whose closure is the test input. Composition therefore preserves finite dependence, including dependence on the tag. This gives monotonicity in the input and justifies evaluation at closed inputs. Closedness follows by induction using closure of outputs under entailment.

If g and h are below identity on closed inputs, then W(g,h) is too. Apply monotonicity of application, then semantic η. Thus each rⱼ is below h when f is closed. So is their union with any visible branches. One more η step gives dₙ₊₁,ₛ(f) ⊆ f. A free exact tag now returns h. At the exact code of j, key separation leaves rⱼ and a subset of it. Hence for closed arguments the [successor equation](../formal/FrontierResearch/MixedSelectors/Tags.lean) is

```text
(dₙ₊₁,ₛ f)[j] x₁ … xₖ = dₙ,ⱼ (f[j] (dₙ,ⱼ x₁) … (dₙ,ⱼ xₖ))
```

where k is the arity of s. All inner and outer cuts on the right use j.

**Increasing depth.** Ground in a closed value persists under application to any input. Both rⱼ therefore preserve ground by induction. This gives d₀,ₛ(f) ⊆ d₁,ₛ(f). To increase a wrapped cut, first increase the output cut at a fixed application. Then increase the input cut using monotonicity of application and of the new output cut. Both rⱼ increase. The branch tests stay fixed, so the whole sequence increases.

**Recovery.** For closed f every token a in f reappears at every depth n ≥ sizeOf(a). First, if two cuts recover tokens up to size n, W built from them does too. For token a take the closure of its finite domain list. Every required token there is smaller than a, so the input cut supplies all the listed requirements. The output cut restores the result token, whose size is at most that of a. Ground has empty domain and ground as result. This argument works once or twice, hence for either arity.

Now induct on depth, simultaneously for both coordinates. No token has size zero. Ground persists. For an arrow token us → b at depth n+1, apply f to the closure of us in the tag position. The result contains b with size at most n. By the wrapping argument **both** rⱼ recover b at depth n. Their intersection supplies it without asking for a key. The upper bound by f and this token recovery prove that the increasing union is f.

**The fixed point.** Suppose f is closed and in Uₛ. Testing the free type O = ∀Z.Z on bottom arguments rules out ground, so d₀,ₛ(f) = ⊥ belongs to Lₛ. At a successor it suffices to pass Φ(U,L). The free tests are unchanged. At j the cuts send closed arguments in Uⱼ into Lⱼ by induction. Hence f returns a closed result in Uⱼ by U = Φ(L,U). The outer cut sends it back into Lⱼ. Stability of L and [recovery](../formal/FrontierResearch/MixedSelectors/Recovery.lean) give f in Lₛ. Thus U and L agree on closed values. This suffices for L = Φ(L,L) on **all** values, because Φ uses its first family only on closed inputs.

Two [negative controls](../formal/FrontierResearch/MixedSelectors/Boundary.lean) check the construction. The first projection has the token `arr [] (arr [ground] (arr [] ground))`. Its tag needs no information. With just the key branches, the empty tag loses this token for every choice of cuts. The joint cut recovers it at its size. Also both projections belong to L at K but their union fails. At O use the candidate {⊥, code(I), code(O)} with the last two entries as arguments. Their union has both keys and belongs to none of the three alternatives. This is why the proof uses increasing sequences.

## Substitution, typing and the contradiction

Let Qⱼ = Lⱼ. Our policy allows exactly Qⱼ up to pointwise equivalence at each of I and K. Every candidate is allowed elsewhere. By the fixed point and the free tests, the actual interpretation of each literal j equals Qⱼ. Stability was used only to build these predicates.

Suppose the carrier D is distinct from I and K. Type c in this policy and set w = c ⊥ in the model. Ordinary typing implies w ≠ H. Now guard tag D by requiring candidates to contain w or H. Both selectors pass the binder check in both directions. The [transfer lemma](../formal/FrontierResearch/ProperSubtree/Policy.lean) gives both inclusions for both literals. For the reverse implication at a safe binder, enlarge an arbitrary candidate at D separately by w and by H. Their intersection is the original candidate because w ≠ H. The same Qⱼ still interprets j on every value. For each closed passing f the same increasing sequence recovers f, with every cut passing both before and after the guard. See [original, guarded and recoveryBoth](../formal/FrontierResearch/MixedSelectors/Law.lean).

A variable uses its assigned candidate. A compound type argument filling to I or K must already be that literal, since neither has a closed proper subtree. At a compound argument filling to D, every inserted closed type lies strictly below the root. Both inclusions at I and K give exactly the two directions needed by [comparison under binders](../formal/FrontierResearch/ProperSubtree/Patterns.lean). Transfer at D uses its negative-binder check to put w in the guarded interpretation. Comparison then puts w in the actual candidate of the argument. These facts admit each actual interpretation for substitution, before and after the guard. Apply [instantiate and unrestricted](../formal/FrontierResearch/SelectorUnions/Law.lean) with these admission proofs. No instantiation site is excluded.

For a concrete test replace I and K in N by two different free variables, sharing each between its two occurrences under A and B. Use that compound type argument on a variable of type ∀X.(X→Z)→Z, with Z the first free variable. The binder is unsafe because X is negative in X→Z. [Control.site and checkedSite](../formal/FrontierResearch/MixedSelectors/Control.lean) verify the open typing, the filling to N and an agreeing assignment, then instantiation for every agreeing assignment and passing receiver under each policy.

Finally take a fresh closed result tag distinct from D, I and K and use the candidate of accessible trees. In the [open-law argument](../formal/FrontierResearch/ProperSubtree/Law.lean) the test step fires at D when the map into D sends H to H. Otherwise it returns ⊥. A passing map that fires rules out H in its domain, because H fails the carrier test. The guard then puts w in that domain. The recursive map can be applied to w and the step builds a node with that child. Typing gives an accessible result. Evaluate the open equation at p = ⊥ and this step. The identity fires, so the result is its own child. This [contradicts accessibility](../formal/FrontierResearch/Diagonal/Test.lean). For D equal to I or K use the [bare case](../formal/FrontierResearch/Diagonal/Carrier.lean) directly.

## Status and limit

[Lean verification](../results/mixed-selectors/verification.md) covers the general exclusion, both carriers and the failed shortcuts. No bounded search was used. This extends the negative result for the full rule. Arbitrary one-sided retractions and [TLCA problem 17](../research/problem.md) remain open. An unsafe negative binder, or even a detached closed arrow I→K, falls outside the hypotheses. The arrow itself is a third component.

**Next question.** Can a single policy treat any finite set of positive selector arities? The intersection at a partial tag would remain finite. One would still need a uniform proof of the arity-dependent arrow construction, recovery and admission for every coordinate.
