# Selectors of arbitrary arity at both signs

13 December 2026 · 17-finite-selectors · [issue 57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57)

**The exclusion holds for every finite set of selector arities, including zero.** Write Sₛ = ∀Z.Z→⋯→Z with s inputs and final result Z. Thus S₀ = ∀Z.Z, S₁ = I and S₂ = K. Arrows associate to the right.

Let D be any finite closed System F type satisfying the following conditions.

1. Every proper subtree closed as a detached type is some Sₛ. Both signs, arbitrary repetitions and arbitrarily many different arities are allowed. Equality here is syntactic up to renaming bound variables.
2. Every negative universal in D is safe in the sense of [C031](../research/claims/C031.md). Start positive. Entering an arrow domain reverses the sign. At ∀X.U, follow arrow results and quantifier bodies through U. Within each arrow domain along this path, every occurrence bound by that ∀X must be positive relative to the domain. There may be none.

Then for any source body F(X) in System F **no closed pair** satisfies the two typings and the open law together.

```text
c : F(D) → D
r : ∀Y.(∀X.(X→D)→(X→Y)→F(X)→Y)→D→Y
r[Y] g (c p) =βη g[D] id_D (r[Y] g) p
```

Y, g and p stay open. The two maps in g, the actual identity, both term and type βη, and unrestricted impredicative instantiation all remain. [FiniteSelectors.finiteNoRule](../formal/FrontierResearch/FiniteSelectors/Law.lean) takes a list J of permitted arities. The corollary `noRule` dispenses with the list. Each Sₛ has syntax size greater than s. All subtree sizes are bounded by the size of D, so the list of naturals below that size suffices. This is a bound computed from each type. There is no fixed ceiling on the arity or program size. The Lean statements even allow a separate input type for c and step body under X and Y. See the [source comparison](../sources/components.md).

## An inhabited family requiring every listed arity

For a list J = [j₁,…,jₖ] put

```text
U(A) = Sⱼ₁ → ⋯ → Sⱼₖ → A
P(T) = ∀B.B → T                 (B fresh)
M    = ∀A.((P(U(A) → U(A)) → A) → A).
```

U(A) is A for an empty list. Keep the order and repetitions when constructing U. The list [0,1,2,3] uses the empty type and a ternary selector together with I and K. For a test with all selectors inhabited one can also use [1,2,3].

U(A) has one selector argument for each entry in J. Its terminal A prevents any larger surrounding proper subtree from being closed. Each selector has no closed proper subtree. The first U(A) is negative and the second positive, so each listed selector occurs positively and negatively. Every negative selector is safe. In fact [Carrier.signs](../formal/FrontierResearch/FiniteSelectors/Carrier.lean) proves the following equivalence for **every** test R on signed components.

```text
covers R + M  ↔  (∀ j ∈ J, R + Sⱼ) ∧ (∀ j ∈ J, R − Sⱼ)
```

Whenever 1 and 3 belong to J these tests exclude the positive-list and single-type criteria of [C039](../research/claims/C039.md), the [single K criterion](selector-unions.md), and [I and K together](mixed-selectors.md). At [0,1,2,3], [Control.outside](../formal/FrontierResearch/FiniteSelectors/Control.lean) also checks the earlier shape hypotheses. P is positive and ends at the outer variable A, outside [C008](../research/claims/C008.md). A positive selector returns its own variable, outside the body grammars in [C013](../research/claims/C013.md), [C020](../research/claims/C020.md) and [C022](../research/claims/C022.md). By inspection P is negative within the first domain on the result path, outside [C023](../research/claims/C023.md). The callback takes a type depending on A, outside [C024](../research/claims/C024.md).

Use the [positive option body](../formal/FrontierResearch/Scott/Rule.lean) G(X) = ∀Z.Z→(X→Z)→Z. The occurrence of X lies under two arrow domains. Put `zero_X = ΛZ.λz:Z.λu:X→Z.z` and `some_X x = ΛZ.λz:Z.λu:X→Z.u x`. With the displayed type of g at D = M and F = G, take

```text
seed = ΛA.λh:P(U(A)→U(A))→A. h (ΛB.λb:B.λu:U(A).u)
c    = λp:G(M). p[M] seed (λm:M.m)
r    = ΛY.λg.λm:M. g[Y] (λ_:Y.m) (λy:Y.y) zero_Y.
```

For every J, seed inhabits M. The handler gets the identity on U(A), which needs no element of any selector type. The two programs have the required closed typings. The constructor maps zero to seed and some m to m, even with m open. [Programs](../formal/FrontierResearch/FiniteSelectors/Programs.lean) verifies these typings and conversions and excludes the full law for **all** typed pairs at this M. The choice of G matters. For F(X) = P(X), [C011](../research/claims/C011.md) already rules out a recursor at any inhabited carrier.

## A higher-order candidate argument

The [mixed I and K proof](mixed-selectors.md) suggested varying the number of predicates and the number of inputs separately. We use a semantic version of the reducibility-candidate method. A candidate here is a predicate on [token sets](../formal/FrontierResearch/Model.lean) containing the empty set ⊥. Membership expresses a semantic test. It has no normalization premise. Closed values are sets closed under token entailment. A policy specifies which candidates can be used at each closed type tag. Write f[t] for application to the structural code of t.

The higher-order step quantifies over **families of predicates**. The only sequence of approximations used below is indexed by natural numbers. The proof needs neither a transfinite iteration nor a separate assumption of continuity of every System F candidate.

Fix J, a finite list of natural numbers. The families A,B have a coordinate for every natural s. The coordinates **looked up** during restricted type application are precisely the j in J. For a value f in coordinate s, [Φ(A,B)ₛ](../formal/FrontierResearch/FiniteSelectors/Bounds.lean) imposes two tests on the result of applying f[t] to a list of s closed values.

- At every closed t distinct from all Sⱼ with j in J, the result must be ⊥ or one of the inputs. This is equivalent to preserving every candidate at that tag. For necessity take the candidate of exactly those alternatives. For sufficiency each candidate containing all the inputs contains those alternatives.
- At each t = Sⱼ with j in J, inputs in Aⱼ must yield a result in Bⱼ. This uses j even when s differs from j.

At s = 0 there are no term arguments. The free test requires ⊥ and the other tests require membership in Bⱼ without input hypotheses. [spineTest](../formal/FrontierResearch/FiniteSelectors/Spine.lean) proves the list test equivalent to the nested arrow interpretation by induction on s.

Φ reverses inclusion in A and preserves it in B. A stable predicate contains ⊥ and is closed under unions of increasing sequences. If each Bⱼ is stable, Φ(A,B) is stable coordinatewise. Application commutes with unions in function position, because one function token suffices for each output observation. At restricted tags apply stability of Bⱼ. At free tags fix the inputs. The increasing output sequence takes values in a finite list. The largest of one chosen index for each attained output already realizes the union. This bound can depend on the inputs.

Consider all pairs (A,B) with A stable, Φ(B,A) ⊆ A and B ⊆ Φ(A,B). Let L be the intersection of the first families and U the union of the second families. L is stable by intersection. For each pair,

```text
Φ(U,L) ⊆ Φ(B,A) ⊆ A                 B ⊆ Φ(A,B) ⊆ Φ(L,U).
```

Thus (L,U) is a pair. By variance (Φ(U,L), Φ(L,U)) is also a pair. Extremality gives L = Φ(U,L) and U = Φ(L,U). Let C be the intersection of all stable supersets of U, coordinatewise. Then Φ(C,L) ⊆ L, while Φ(L,C) is stable and contains U. Hence C ⊆ Φ(L,C). The pair (L,C) forces C ⊆ U. Thus U is stable. Now (U,L) is a pair, so L ⊆ U. To obtain equality on closed values we construct explicit approximations.

## Approximations for all arities

Write dₙ,ₛ for the cut at depth n in coordinate s, with J fixed. At depth zero return the greatest value H if f contains ground and ⊥ otherwise. A closed value containing ground contains every token. Application of such a value to any input still contains ground.

Use [semantic abstraction](../formal/FrontierResearch/Tags/Meaning.lean) for λ and write W(g,h)(f) = λx.h(f(g x)). Iterate this operation by arity as in [Arrows](../formal/FrontierResearch/FiniteSelectors/Arrows.lean).

```text
A₀(g)     = g
Aₛ₊₁(g)   = W(g,Aₛ(g))
```

Thus Aₛ(g)(h) first applies g to each of s closed inputs, feeds those inputs to h, then applies g once to the output. For s = 0 that last cut remains.

To construct dₙ₊₁,ₛ(f), abstract over the raw tag t. Put h = f t and rⱼ = Aₛ(dₙ,ⱼ)(h). Return the union of the following token sets **before** applying any term arguments.

- Include h if t exposes the key of a type other than all listed selectors.
- Include rⱼ for each j in J whose selector key is visible in t.
- Always include the part of h common to every rⱼ with j in J.

A partial tag can have several visible keys or none. No branch needs a test for an absent key. Each successful observation requires only finite evidence. A visible key uses one token. The common branch collects one finite list of requirements from h and one from each listed arity. Concatenate them by induction on J. Application needs one function token and a finite domain list. For abstraction the requested token determines a fixed test input, the closure of its domain. Composition preserves finite dependence. This proves monotonicity in the input and justifies evaluation at closed inputs. The construction also preserves closure under entailment.

**The empty list.** For the empty list a bare intersection over j would be the greatest value, even at bottom. Intersecting with h gives exactly h. [Boundary.emptyCut](../formal/FrontierResearch/FiniteSelectors/Boundary.lean) shows each positive depth is then the identity on closed values. [Sets](../formal/FrontierResearch/FiniteSelectors/Sets.lean) proves that the policy and all cuts depend only on membership in J. Reordering or duplicating names can still change the example type M.

**Exact tags.** If two cuts are below identity on closed inputs, W built from them is too, by monotonicity of application and semantic η. Induct on depth and on arity to conclude rⱼ ⊆ h for closed f. Each branch is below h, so one more η step gives dₙ₊₁,ₛ(f) ⊆ f. A free exact tag now returns h. At the exact code of Sⱼ with j in J, injectivity of the selector types and separation of keys leave rⱼ together with a subset of it. Hence [atSlot](../formal/FrontierResearch/FiniteSelectors/Tags.lean) gives

```text
(dₙ₊₁,ₛ f)[Sⱼ] x₁ … xₛ = dₙ,ⱼ (f[Sⱼ] (dₙ,ⱼ x₁) … (dₙ,ⱼ xₛ)).
```

**Increasing depth.** Both h and every rⱼ preserve ground, by induction. Thus d₀,ₛ(f) ⊆ d₁,ₛ(f). To increase W, first increase the output cut at a fixed application. Then increase the input cut, using monotonicity of application and of the new output cut. Iterate over s. Each rⱼ increases, and the key tests stay fixed. This proves inclusion at successive depths on closed values.

**Recovery.** A token a of a closed f occurs in dₙ,ₛ(f) at every depth n at least its Lean size. First observe that W preserves recovery up to size n. For a request a, use the closure of its domain list as input. Each listed requirement is smaller than a, so the input cut supplies all of them. The output cut recovers the result token, of size at most that of a. Ground has empty domain and ground as result. Iteration over s therefore uses the same depth regardless of arity.

Now induct on n for all s at once. No token has size zero. Ground persists. For an arrow token us → b in f of size at most n+1, apply f to the closure of us in the tag slot. Then h contains b, of size at most n. Every rⱼ recovers b by the induction hypothesis and the W argument. The common branch supplies b even without a key. This proves [token recovery and equality of the increasing union with f](../formal/FrontierResearch/FiniteSelectors/Recovery.lean).

**Closing the gap between the bounds.** Suppose f is closed in Uₛ. Choose a fresh closed tag outside the list and test it with s bottom arguments. The only permitted result is ⊥. This rules out ground in f, also when s = 0. Thus the initial cut is ⊥ in Lₛ. At a successor depth it suffices to pass Φ(U,L). At free tags use unchanged results. At Sⱼ, every cut input from Uⱼ lies in Lⱼ by induction. Since U = Φ(L,U), the result of f lies in Uⱼ and is closed. The outer cut puts it in Lⱼ. Stability of L and recovery give f in Lₛ. The two bounds agree on closed values. Hence L = Φ(L,L) on **all** values, since Φ only consults its first family on closed inputs.

## From the predicates to the open law

At Sⱼ for j in J allow exactly Qⱼ = Lⱼ up to pointwise equivalence. Leave all other tags unrestricted. By the fixed point and the two tests, the interpretation of the literal Sₛ equals Qₛ for every s. This last equality even holds when s is outside J. Only listed tags impose restrictions. [Law](../formal/FrontierResearch/FiniteSelectors/Law.lean) uses this distinction throughout.

If D is a listed selector, use the earlier [bare-carrier theorem](../formal/FrontierResearch/Diagonal/Carrier.lean) directly. Otherwise D has an unrestricted tag. Type c in the original policy and let w be its semantic application to ⊥. Ordinary typing implies w ≠ H. Add the guard that every candidate at D must contain w or H. Each selector has both binder checks. The [transfer argument](../formal/FrontierResearch/ProperSubtree/Policy.lean) thus gives both inclusions at each literal. A lost test at a safe binder is recovered by enlarging its candidate separately by w and by H. The two enlargements intersect in the original candidate. Consequently `guarded` identifies the same Qₛ after guarding. For closed passing f, `recoveryBoth` gives the same increasing cuts with the same limit and each cut passing both tests.

A variable uses its assigned candidate. A compound argument filling to Sⱼ must itself be that literal, since a selector has no closed proper subtree. For a compound filling to D every inserted type is a detached closed proper subtree. The two inclusions give the required direction at each hole in the [comparison under binders](../formal/FrontierResearch/ProperSubtree/Patterns.lean). The safety condition on D transfers w into its guarded interpretation. Comparison puts w into the actual candidate of the pattern. Thus the original and guarded policies each admit the interpretation of every type argument. Apply [instantiate and unrestricted](../formal/FrontierResearch/SelectorUnions/Law.lean) without changing the substitution identity or excluding any site.

Finally choose a closed result tag outside D and all listed selectors. At that tag take the candidate of accessible trees. The [test step](../formal/FrontierResearch/ProperSubtree/Law.lean) fires at D when the map into D sends H to H. Otherwise it gives ⊥. A passing map that fires excludes H from its domain, since H fails the carrier test. By the guard the domain contains w. The recursive map can be applied to w, and the step builds a node with that child. Typing gives an accessible result. Use this step and p = ⊥ in the open equation. The identity fires, forcing the result to be its own child. This [contradicts accessibility](../formal/FrontierResearch/Diagonal/Test.lean).

## Tests of the proof

[Boundary](../formal/FrontierResearch/FiniteSelectors/Boundary.lean) and [Control](../formal/FrontierResearch/FiniteSelectors/Control.lean) test the following claims directly.

- **A key is insufficient.** The first ternary projection has the token `arr [] (arr [ground] (arr [] (arr [] ground)))`. Its tag has empty requirements. Keeping just the visible-key branches loses the token for every choice of cuts. The common branch recovers it at its size.
- **Arbitrary unions still fail.** The first and last ternary projections pass. At a fresh tag take inputs code(I), ⊥, code(S₀) in the candidate containing exactly these three values. The union of the projections yields both distinct keys, outside that candidate. This works even when I and S₀ are themselves restricted.
- **Zero interacts with three.** Take a closed semantic value that returns the first ternary projection at the exact tag S₃ and ⊥ at every other exact tag. It uses one positive key test. It passes Q₀ exactly when 3 belongs to J. Otherwise the candidate {⊥} at S₃ rejects it. In particular the old [single S₀ predicate](../formal/FrontierResearch/ProperSubtree/Both.lean) rejects it. Reusing that old predicate at S₀ with the new predicate at S₃ loses admission of the literal S₀. The failure concerns this proposed policy.
- **An actual compound instance.** For J = [0,1,2,3], replace the four selectors of U(A) by different free variables. Each variable is shared across the two copies of U under A and B. Instantiate a term variable of type ∀X.(X→Z)→Z, with Z the first free variable. This binder is unsafe because X is negative in X→Z. The argument fills to M. An agreeing assignment exists, and the application passes for every agreeing assignment and passing receiver before and after the guard. The checked constructor supplies an actual guard.

## Status and limit

The [verification record](../results/finite-selectors/verification.md) separates the ordinary proof, Lean statements, controls and replay. No bounded search was used. This excludes the full rule under the two stated conditions. The general [TLCA problem 17](../research/problem.md) and arbitrary one-sided retractions remain open. A negative universal with an unsafe domain is outside this argument. Even with safe binders a detached arrow I→K introduces a component outside this class.

**Next question.** Can the same policy handle closed components built from selectors by arrows? For example a pattern filling to I→K can now contain proper holes. One must justify candidate admission at the arrow itself as well as at both leaves.
