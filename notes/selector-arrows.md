# Closed arrows between selectors at both signs

13 December 2026 · 17-selector-arrows · [issue 59](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/59) · [verification](../results/selector-arrows/verification.md)

**The full open rule fails for this larger class.** The new step handles substitution into a restricted arrow. Its candidate must agree both with the interpretation of a single variable and with the interpretation of an arrow whose two sides contain separate variables. For the policy below this works exactly when the restricted list includes both children of every listed arrow.

## Statement

Write Sₛ = ∀Z.Z→⋯→Z with s inputs and final result Z. Thus S₀ = ∀Z.Z, S₁ = I and S₂ = K. Generate finite closed components by

```text
C ::= Sₛ  (s ≥ 0)  |  C → C
```

Let D be a closed finite System F type. Assume the following two conditions.

1. Every proper subtree of D that is closed when detached belongs to this grammar. Check all levels, including inside closed children. Both signs, repetitions, and arbitrarily nested arrows are allowed. D itself need not belong to the grammar.
2. Every negative universal in D is [safe in the sense of C031](../research/claims/C031.md). Start positive and flip the sign at every arrow domain. For a negative ∀X.T follow the arrow results and quantified bodies in T. Within each arrow domain encountered on that path, every occurrence bound by this ∀X must be positive relative to that domain. There may be none.

For any source body F(X), **no closed pair** has both displayed typings and the open equation together.

```text
c : F(D) → D
r : ∀Y.(∀X.(X→D)→(X→Y)→F(X)→Y)→D→Y
r[Y] g (c p) =βη g[D] id_D (r[Y] g) p
```

Y, g and p stay open. The law uses both maps, the identity at D and congruence with term and type βη. Instantiation remains unrestricted, including impredicative instances. [SelectorArrows.noRule](../formal/FrontierResearch/SelectorArrows/Law.lean) even permits an independent input type for c and a step body in the scope of X and Y. The displayed case matches the [project's source comparison](../sources/components.md). No quantitative bound on types or programs occurs in the theorem.

## An inhabited case beyond the selector theorem

Use any generated C. Write arrows right associatively and take B fresh in P.

```text
U(A) = C → A
P(T) = ∀B.B → T
M(C) = ∀A.((P(U(A) → U(A)) → A) → A)
G(X) = ∀Z.Z → (X → Z) → Z
```

Take **C = (I → K) → (S₃ → S₃)**. A closed inhabitant of C is λf:I→K.λx:S₃.x. The two copies of U(A) place C at opposite signs. The outer A keeps every surrounding proper subtree open when detached. For any test R on a type and its sign, let covers(R,p,T) test every detached closed proper subtree of T, starting at sign p. [Carrier.signs](../formal/FrontierResearch/SelectorArrows/Carrier.lean) proves

```text
covers(R,+,M(C))  ↔  (R(+,C) ∧ covers(R,+,C)) ∧ (R(−,C) ∧ covers(R,−,C)).
```

This forces both signs of every component. For any arrow C it rules out the [selector-only condition](finite-selectors.md), a positive-only list, a single exact type and the absence of detached closed subtrees. [Control.outside](../formal/FrontierResearch/SelectorArrows/Control.lean) also checks that this example falls outside the returning, Mendler iterator shape and fibre body tests. Two more distinctions follow directly from syntax. In [C024](../research/claims/C024.md) the argument to the callback is closed and has a simple body over its own bound variable. Here it still uses A. In [C037](../research/claims/C037.md) and [C038](../research/claims/C038.md) the argument of the outermost arrow begins with ∀X. Here it begins with an arrow. These last comparisons are ordinary observations.

Use G as the test body to make all three types inhabited. For F = P, [C011](../research/claims/C011.md) already rules out a recursor at any inhabited D. The general theorem covers both choices.

At D = M(C) the [three inhabitants](../formal/FrontierResearch/SelectorArrows/Programs.lean) have the following descriptions. Here g has the step type above with F = G. The zero constructor is zeroₓ = ΛZ.λz:Z.λf:X→Z.z.

```text
seed  = ΛA.λh:P(U(A)→U(A))→A. h (ΛB.λb:B.λu:U(A).u)
c₀    = λp:G(D). p[D] seed (λm:D.m)
r₀    = ΛY.λg.λm:D. g[Y] (λ_:Y.m) (λy:Y.y) zero_Y
```

The constructor sends zero at D to seed and sends a successor with open argument x to x. The recursor example supplies the type. The exclusion applies to **every** well-typed c and r at this carrier. In particular the failure cannot be explained by either program type being empty.

## Ordinary proof

### Choose the tags

Use the [tagged token model](../formal/FrontierResearch/Diagonal/Policy.lean). Values are sets of finite observations, ordered by inclusion. ⊥ is empty. A closed value is closed under entailment. The greatest value H contains the ground observation. A candidate is a predicate containing ⊥. At an arrow, test all closed inputs passing the domain predicate. A universal tests every closed type tag with each candidate allowed there by a policy. Distinguish closedness of a semantic value from absence of free variables in a type or program.

[Tree](../formal/FrontierResearch/SelectorArrows/Tree.lean) parses a quantified type by counting the possible inputs, then comparing the entire type with the corresponding selector. It parses an arrow by parsing both children. Parsing succeeds with tree i exactly at its represented type Tᵢ. Filter the list of strict subtrees of D with this parser to get J. The list can be empty and can repeat entries. Its members are exactly the generated strict subtrees. Every entry is smaller than D, so D stays free even if it too is an arrow of the grammar. Every closed proper subtree of a listed type is also listed, by transitivity and condition 1. Call this property Nested(J).

### Solve the candidate equations together

Use a predicate family on **all** trees. Only J will restrict the admissible candidates at type application. Write f[t] for application to the exact code of t. For families A,B define Φ(A,B) by the following tests.

- At i = a→b, require Bᵦ(f x) for each closed x passing Aₐ.
- At Sₛ, take any s closed values x₁,…,xₛ. At a free closed tag t require f[t] x₁…xₛ to equal ⊥ or one of these inputs. At Tⱼ for j in J, if all inputs pass Aⱼ then the output must pass Bⱼ. For s = 0 the tuple is empty.

The test reverses inclusion in A and preserves it in B. Call a predicate stable when it contains ⊥ and is closed under unions of increasing sequences. If B is stable then so is Φ(A,B). Application at fixed arguments commutes with these unions. At a free tag the increasing outputs draw from a finite list, so [one stage attains the union](../formal/FrontierResearch/SelectorUnions/Chains.lean).

[Bounds](../formal/FrontierResearch/SelectorArrows/Bounds.lean) takes all pairs (A,B) with A stable, Φ(B,A) ⊆ A and B ⊆ Φ(A,B). Let L be the intersection of their first coordinates and U the union of their second coordinates. This union forms a predicate by existential quantification over pairs. It imposes no closure of a candidate under arbitrary unions of values.

Variance makes (L,U) another such pair, then also (Φ(U,L),Φ(L,U)). Extremality gives L = Φ(U,L) and U = Φ(L,U). Let V be the least stable enlargement of U. Then Φ(V,L) ⊆ L and U ⊆ Φ(L,V). Stability of the latter implies V ⊆ Φ(L,V). Thus (L,V) is a pair and V ⊆ U. Now U is stable. The swapped pair (U,L) qualifies, hence L ⊆ U.

### Approximate and recover

[Tags](../formal/FrontierResearch/SelectorArrows/Tags.lean) defines simultaneous cuts dᵢⁿ. At depth zero the cut keeps every token if ground is present and keeps none otherwise. At the next depth the arrow clause is

```text
d(a→b,n+1,f) x = d(b,n,f (d(a,n,x)))      for closed x.
```

At a **selector** the input is first a tag t. Set h = f t. For each j in J let hⱼ wrap h by [cutting each of s inputs and the output](../formal/FrontierResearch/FiniteSelectors/Arrows.lean) with dⱼⁿ. For s = 0 cut just the output. Take the union of these branches.

1. Include h when t exposes a free key.
2. Include hⱼ whenever t exposes the key of Tⱼ.
3. Always include the intersection of h with all hⱼ for j in J.

The third branch works for partial tags exposing no key. For empty J it is h. All tests use positive finite evidence. The common branch needs only finitely many witnesses because J is finite. The cuts preserve closedness and stay below the original closed value by monotonicity and semantic η. At an exact selected tag only its own wrapped result remains. At an exact free tag the result is h.

[Recovery](../formal/FrontierResearch/SelectorArrows/Recovery.lean) first shows that ground survives every cut. This starts the proof that cuts increase with depth. For the arrow step increase the cut on the result, then use monotonicity in the cut input. For a selector the keyed and common branches grow together.

Every token of a closed f returns by depth equal to its size. Ground was handled separately. For an arrow observation with finite requirements u and output token b, both b and each token in u are strictly smaller. At an arrow component the previous cut on the input recovers each requirement in the closed hull of u. The application therefore still has b, which the previous result cut recovers. At a selector, application to the hull already has b. Each wrapped hⱼ keeps b by [the wrapping lemma](../formal/FrontierResearch/MixedSelectors/Arrows.lean) at the previous depth, so the common branch suffices. The union of the cuts is f.

If a closed f belongs to Uᵢ it cannot have ground. At a selector choose a fresh free tag and feed s copies of ⊥. The output must be ⊥, while ground would propagate. At an arrow feed ⊥ in the lower domain predicate and apply induction to the upper result predicate. Thus its zero cut passes Lᵢ. By induction on n every dᵢⁿ f passes Lᵢ. At an arrow, cut each closed upper input into the lower domain, apply f and cut the upper result into the lower result. At a listed selector tag do the same for the whole input tuple. Free tags already pass unchanged.

Increasing recovery and stability give Uᵢ = Lᵢ on closed values. Since Φ tests only closed inputs, L = Φ(L,L) holds on **all** values. Take Q = L.

### Admit substitutions before and after guarding D

Let W allow exactly the predicate Qⱼ at Tⱼ in J, up to pointwise equivalence, and all candidates elsewhere. The [literal interpretation](../formal/FrontierResearch/SelectorArrows/Law.lean) of every Tᵢ is Qᵢ. At an arrow this follows by induction. At a selector use the fixed point. The free test is exact because the candidate containing precisely ⊥ and the input tuple is allowed.

For w ≠ H let W′ add the requirement at D that a candidate contain w or H. D was free. Every generated component passes the binder check at both signs. [Transfer](../formal/FrontierResearch/ProperSubtree/Policy.lean) therefore gives both inclusions between its interpretations under W and W′. At a safe binder the two enlarged tests add w and H separately. Their intersection recovers the original predicate. The same Q and the same increasing cuts recover each passing closed value before and after guarding.

Write accepts(W,V) when, for every legal type assignment and agreeing W-candidates, the V-interpretation of **any** type argument is allowed by W at its filled tag. For V = W or W′, both inclusions hold at each selected literal. When an argument fills to Tⱼ in J, Nested(J) provides coverage at both signs below it. Apply [comparison under binders](../formal/FrontierResearch/ProperSubtree/Patterns.lean) in both directions, also allowing a variable at the root. The actual argument predicate is exactly Qⱼ. This admits, for example, a whole variable or two independent holes for the same arrow. All other tags are free in W.

[Admission](../formal/FrontierResearch/SelectorArrows/Admission.lean) also proves **necessity** for this policy. If a→b is listed, the argument X→Y must give the same arrow predicate for every allowed choice at a and b. If b were free, its total predicate would admit H at the arrow, impossible by the ground test. If a were free, take Qᵦ on the right. The identity passes from {⊥} but fails from the total predicate at H. Thus both children must be listed. Induction yields Nested(J). This necessity works for any V. Sufficiency uses V = W or the stated W′.

Finally take w to be the semantic c applied to ⊥. The constructor typing gives w ≠ H. Condition 2 transfers w into the guarded carrier. For a compound argument filling to D, comparison at its proper holes places w in the argument predicate. A variable already carries its own guard. This proves accepts(W′,W′) as well as accepts(W,W). The original [substitution and open typing lemmas](../formal/FrontierResearch/SelectorUnions/Law.lean) apply to the actual predicates with no extra closure operation.

Choose a fresh closed answer tag outside J and D. Use the candidate of accessible trees at that tag. The [semantic step](../formal/FrontierResearch/ProperSubtree/Law.lean) returns ⊥ unless the tag is D and the first map sends H to H. In that case H cannot belong to the map's domain candidate, since H fails D. The guard then gives w in that domain. Apply the recursive map to w and build a node with that child. Typing gives an accessible result. In the open equation take this step and p = ⊥. The identity fires, forcing the result to be its own child. This [contradicts accessibility](../formal/FrontierResearch/Diagonal/Test.lean).

## Controls and limit

- [Control.site and activated](../formal/FrontierResearch/SelectorArrows/Control.lean) fill (X₀→X₁)→(X₂→X₂) with I, K and S₃. The variable X₃ fills to the same C. The larger argument replaces C inside M under A and B. Both compound arguments instantiate a variable of type ∀X.(X→X₀)→X₀. The larger one is a proper match at an unsafe receiver. Both policies admit the instances. The actual constructor supplies the guard.
- A list containing only C loses substitution. Even omitting just the left or just the right child of I→K fails. The proof uses semantic candidates, with no definability claim for them.
- At I→K take the two constant functions returning the first and second projections. Both pass. Applying their union to ⊥ produces the union of the projections, rejected by the [three-value test](../formal/FrontierResearch/ProperSubtree/Selector.lean) at S₀. The sample leaves S₀ free. The final example in the [verification record](../results/selector-arrows/verification.md) checks this failure of arbitrary unions for the actual arrow predicate.
- [Boundary.cross](../formal/FrontierResearch/SelectorArrows/Boundary.lean) uses a closed semantic value at I. At the tag E→E it returns the identity after one input, otherwise ⊥. It passes Q at I exactly when E→E is selected. A free tag allows {⊥}, which rejects the identity. Any earlier selector-only solution therefore rejects the same value. Reusing that old predicate only at I loses even the literal I. The sample uses E = S₃.
- [Control.extendsPrevious and limitCase](../formal/FrontierResearch/SelectorArrows/Control.lean) prove inclusion of the selector-only class and test its new boundary. B = ∀Z.(I→Z)→Z is safe at both signs but is neither a selector nor an arrow. B→I passes the binder check and fails the new subtree test.

The [verification record](../results/selector-arrows/verification.md) separates checked Lean claims from this argument and from repository experiments. No bounded search supports the result. The unrestricted [TLCA problem](../research/problem.md) and arbitrary one-sided retractions remain open.

**Next question.** Can the same interpretation handle B as a detached component at both signs? At a free tag its input now ranges over maps I→Z. The finite list of actual selector inputs used to attain the union no longer supplies the required test.
