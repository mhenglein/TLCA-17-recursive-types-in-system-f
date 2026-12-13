# Increasing unions for the two-input selector

13 December 2026 · 17-selector-unions · [issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49)

**Increasing unions suffice.** Let K = ∀Z.Z→Z→Z. Take any finite closed System F carrier N satisfying these two conditions.

1. Every proper subtree that is closed on its own equals K. K may occur repeatedly and at either sign.
2. Every negative universal of N is safe in the sense of [C031](../research/claims/C031.md). Count from a positive root and reverse sign on entering an arrow domain. At ∀X.U follow arrow results and quantifier bodies in U. In each arrow domain on this path, X must occur only positively or be absent, counting afresh from that domain.

Then **no two closed programs** with the following types satisfy the displayed equation with Y, g and p open.

```text
c : F(N) → N
r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
r[Y] g (c p) =βη g[N] id_N (r[Y] g) p
```

Use any source body F(X) in System F. The [Lean theorem](../formal/FrontierResearch/SelectorUnions/Law.lean) even allows the input type of c and the step body in r to be independent. It refutes [raw conversion](../formal/FrontierResearch/Algebra/Law.lean) with both term and type β and η. The two program typings allow unrestricted impredicative instantiation.

## A mixed example

Write P(T) = ∀B.B→T with B fresh. Arrows associate to the right.

```text
T(A) = K → (K → A → A) → A
N    = ∀A.((P(T(A)) → A) → A)
```

The first K occurs negatively and the second positively. These are all the closed proper subtrees. The negative K is safe because each domain is Z itself. [Control](../formal/FrontierResearch/SelectorUnions/Control.lean) checks the signs, safety, exclusion and all four typings below.

| Body | Constructor | Recursor |
| --- | --- | --- |
| X | λn:N.n | The reader below with the step type for X |
| P(X) | λp:P(N).p[I] id | The same reader with the step type for P(X) |

Here I = ∀Z.Z→Z, id = ΛZ.λx:Z.x and first = ΛZ.λx:Z.λy:Z.x. Given the step g at Y, the reader ignores g.

```text
reader[Y] g n = n[Y] (λp:P(T(Y)). p[I] id first (λk:K.λa:Y.a))
```

Indeed p[I] id has type T(Y). Its two arguments have types K and K→Y→Y. Both program types therefore have inhabitants even though no pair can satisfy the equation.

The [first round](../research/claims/C039.md) tests positive components with further internal conditions, or just O = ∀Z.Z, or just I. This N fails all three tests. It also fails the no-closed-subtree condition. The positive P binds B and ends at A, outside [C008](../research/claims/C008.md). The positive K returns its own variable, impossible for a positive universal in the body grammars of [C013](../research/claims/C013.md) and [C020](../research/claims/C020.md). The carrier is propositionally false as required by [C011](../research/claims/C011.md). The [C014](../research/claims/C014.md) argument inside P has one closed input before A. Here there are two inputs and one depends on A. The outer handler starts with an arrow where [C033](../research/claims/C033.md) through [C037](../research/claims/C037.md) use a quantifier. These comparisons concern the hypotheses of the earlier results.

## The coupled equations

Use the [filter model](../formal/FrontierResearch/Model.lean). Values are sets of tokens ordered by inclusion. A closed value contains every token entailed by any of its tokens. Bottom ⊥ has no tokens. A candidate is any predicate on values containing ⊥. Write f[t]xy for semantic application first to the [structural code](../formal/FrontierResearch/Diagonal/Code.lean) of t, then to x and y.

For predicates A,B define Φ(A,B) by the following two requirements on f.

- For every closed type t ≠ K and closed x,y, the output f[t]xy belongs to {⊥,x,y}.
- For closed x,y in A, the output f[K]xy belongs to B.

The first clause is equivalent to preserving every candidate at t. Test with {⊥,x,y} for necessity. Every candidate containing both inputs contains those three possible outputs. The second clause reverses inclusion in A and preserves it in B.

Call a predicate stable here if it contains ⊥ and is closed under unions of increasing sequences indexed by natural numbers. If B is stable, so is Φ(A,B). For fixed inputs, application preserves inclusions and commutes with unions in the function position. Each output token needs a single function token. At K use stability of B. Elsewhere the outputs lie in a fixed finite set. Choose one index for each output that occurs. Take their maximum. This stage contains every earlier or later output, so the union is attained. Its index may depend on the inputs.

The [old counterexample](../formal/FrontierResearch/ProperSubtree/Selector.lean) still applies. At O the two projections can return the incomparable codes for I and O. Their union falls outside the three-element test. `Control.separation` checks both projections, their rejected union and stability under increasing unions for the candidate Q constructed below.

[Chains](../formal/FrontierResearch/SelectorUnions/Chains.lean) takes all pairs (A,B) with A stable and

```text
Φ(B,A) ⊆ A,      B ⊆ Φ(A,B).
```

Intersect the first coordinates to get L and unite the second coordinates to get U. Stability passes to the intersection. Variance makes (L,U) another pair. Applying variance and stability of Φ once more shows that (Φ(U,L),Φ(L,U)) is a pair. Extremality now gives both equations

```text
L = Φ(U,L),      U = Φ(L,U).
```

To show U stable, intersect **all stable supersets** of U to get C. This avoids assuming that a single round of limits is idempotent. We have Φ(C,L) ⊆ Φ(U,L) = L. Also Φ(L,C) is stable and contains U, so C ⊆ Φ(L,C). The pair (L,C) forces C ⊆ U. Now (U,L) is a pair by the equations, hence L ⊆ U.

## Two inputs at one depth

[Cut](../formal/FrontierResearch/SelectorUnions/Cut.lean) defines d₀(f) to contain every token if f contains ground and none otherwise. For dₙ₊₁(f), abstract over three raw arguments t,x,y. Return the union of the following outputs.

- f t x y when t contains a key of some type other than K, otherwise ⊥.
- dₙ(f t (dₙ x) (dₙ y)).

A partial tag may contain several keys. The first branch requires only positive evidence. Each successful token depends on finitely many tokens of each input, by composition and finite dependence of application. In particular dₙ preserves inclusion in its argument. The semantic abstractions evaluate on closed inputs and preserve closedness.

For closed f, dₙ(f) ⊆ f. At depth zero use the fact that ground entails every token. In the successor step apply the induction hypothesis to both argument cuts and the outer cut. Monotonicity of application bounds the second output by the first branch's unfiltered value. Three semantic η steps give inclusion on the function itself. Thus at exact codes other than K the successor returns the full result on closed inputs. At K only the second branch survives.

To prove that the cuts increase, first observe that ground persists at every depth. A closed value containing ground returns ground on every input. Thus d₀(f) ⊆ d₁(f). For the induction step keep the first branch unchanged. In the second, increase the outer depth at a fixed application result. Then increase both inner depths using monotonicity of application and of the new outer cut. This proves dₙ(f) ⊆ dₙ₊₁(f).

[Recovery](../formal/FrontierResearch/SelectorUnions/Recovery.lean) proves that a token a of a closed f appears at every n ≥ sizeOf(a). Ground was handled above. An arrow token with requirements us and result b gives b on the closure of us in the tag slot. For the other two slots take the closures of the domain lists of b and of its result. Every listed requirement is smaller than the original token. The induction hypothesis restores them in the cut arguments. The final output token also fits the reduced depth. Ground in an intermediate position has empty requirements and ground as its result. This handles partially applied values. Consequently the increasing union is f.

If closed f belongs to U, testing O at ⊥,⊥ rules out ground. Hence d₀(f) = ⊥ belongs to L. To put dₙ₊₁(f) in Φ(U,L), use unchanged results away from K. At K take closed x,y in U. Both cuts lie in L by induction, so `f[K] (dₙ x) (dₙ y)` lies in U and is closed. Its cut lies in L by induction again. Stability of L and recovery give f in L.

Thus L and U agree on closed inputs. That suffices for **L = Φ(L,L) on all values**, since Φ checks the first predicate only on closed arguments. No agreement on arbitrary raw inputs is assumed.

## Substitution, typing and the open law

Set Q = L. At tag K require exactly Q, up to pointwise equivalence. At other tags allow every candidate. By the three-output characterization and the fixed point, the literal interpretation of K is Q. Only the construction of Q used stability. Arbitrary candidates at free tags and the ordinary [type substitution identity](../formal/FrontierResearch/Diagonal/Policy.lean) remain intact.

For N ≠ K, type c in this policy and let w be c applied to ⊥. Ordinary typing excludes the greatest value H as w. At N now require each candidate to contain w or H. The literal K has both binder checks. [Transfer](../formal/FrontierResearch/ProperSubtree/Policy.lean) therefore gives both inclusions at K. The reverse direction uses the two enlargements by w and H at a safe binder. Their intersection recovers the original candidate because w ≠ H. The same Q and the same increasing sequence work before and after this guard, as checked by `recoveryBoth`.

K has no closed proper subtree. A compound instance filling to K must be literal K. A variable uses its assigned candidate. At a pattern filling to N, equality at K gives both inclusions required at holes, including beneath binders. [Comparison](../formal/FrontierResearch/ProperSubtree/Patterns.lean) and transfer of w at N now admit the actual interpretation of every type argument. [Law](../formal/FrontierResearch/SelectorUnions/Law.lean) checks admission in both policies, instantiation and open typing with no excluded sites. In the example, `site` fills both Ks with one variable under A and B at an unsafe receiver. `guardedSite` exhibits an allowed assignment and checks that application for every allowed assignment and passing receiver. If N = K, the earlier [no-hole theorem](../formal/FrontierResearch/Diagonal/Carrier.lean) applies directly.

Finally use the [exact component argument](../formal/FrontierResearch/ProperSubtree/Exact.lean). At a fresh closed result tag use the predicate of accessible trees. The test step fires at tag N when the map into N sends H to H. A passing map cannot do so on a domain containing H. The guard then puts w in its domain, allowing the recursive call on w. The step builds a node with that child. By typing, the whole result is accessible. In the [open equation](../formal/FrontierResearch/ProperSubtree/Law.lean) choose p = ⊥ and this step. The actual identity fires, making the result its own child, [a contradiction](../formal/FrontierResearch/Diagonal/Test.lean). This uses both maps in g.

## Scope and verification

This excludes a family for the full open recursion rule. It leaves arbitrary one-sided retractions and [Problem 17](../research/problem.md) open. A negative Church numeral component already has an unsafe binder. Another limit arises even with safe binders. Can one handle **both I and K** as distinct closed proper components at mixed signs? The current free-tag clauses for each assume unrestricted candidates at the other.

The [proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f5bad0bf3a7705964b93d0c463b57130accd1bef) uses [the first-round dependency](proper-subtree.md) as integrated on main `deff940ad87dfbfa9c63485da4499af9533a0584`. The [verification record](../results/selector-unions/verification.md) gives the starting base, exact checks and scope. There is no bounded search. To check the five new files with Lean 4.33.1, run these commands from the project root.

```sh
export LEAN_NUM_THREADS=1
cd formal
lake build +FrontierResearch.SelectorUnions.Control
lake env leanchecker --fresh FrontierResearch.SelectorUnions.Control
```

The shared root and audit stay with the integrator. They do not import these new files on this branch. [Issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) records the revision, checks and handoff.
