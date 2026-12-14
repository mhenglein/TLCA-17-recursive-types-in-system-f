# One fresh tag forces use of the outer handler

14 December 2026 · 17-AV · [Issue 82](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/82) · [Base d0d1221](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d0d1221fafe692ae13690c0414da119e1fa54b96)

**Theorem.** In the [fixed constructor Cₘ](reply-functions.md#statement), suppose the typed reply m uses any variables of its context except the outer handler h. Then no closed typed recursor R satisfies

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p

on free Y,s,p. The same holds if m converts to such a typed reply. The child n, input p, local operation l' and all other arguments can be used arbitrarily. No restriction is placed on type instantiation, the form of the maps passed to a package or the number of calls.

The method changes the choice of predicates at a single fresh type tag. The key observation is that one reader needs only countably many upper bounds. In contrast, the identity on the accessible trees cannot factor even up to inclusion through any predicate with countably many bounds.

## The exact setting

Write

    P X = ∀Z.Z→X                    K X = ∀Y.(Y→X)→P Y→X
    L X = P X→(K X→X)→X            Q X = ∀J.(J→X)→(X→J)→L J→X
    H X = Q X→X                    N   = ∀A.H A→A.

The constructor uses a fixed reader and a fixed direct call. Its indirect request at D is a(n[D] m), with a:D→A. Only m:H D changes. In [ΓD](../formal/FrontierResearch/Layered/Environment.lean) the free type variables are A,B,Z,D. The term variables in order from index zero are

    l':L D, b:A→D, a:D→A, z:Z, n:N, k:K B, l:L B,
    g:A→B, f:B→A, h:H A, p:P N.

The [earlier necessary condition](reply-arguments.md#a-necessary-condition-for-any-reply) applies to **any** typed reply. In particular take the [sample F](reply-finite.md#one-handler-for-every-finite-set). At D = S→trees, F(q)(x) is a marked tree whose child i is q[i] id id ⊥ x, ignoring an extra argument. Here i denotes a lower type tag. A full law requires one earlier description d for A such that for each description t naming S with d ≠ t⁺, some passing environment has m equal to F as whole graph values. The description t⁺ names S→trees. Descriptions B,Z and the term inputs in this condition may depend on t. In particular t = d is allowed by the syntactic size of d, regardless of any semantic equality.

We show that an absent h prevents **any** such copy. We work entirely in the lower graph model until applying the necessary condition. Graph values are sets of tokens. Closed means closed under entailment. Write ≤ for inclusion. Application is monotone in both arguments. Graph equality is used to test the consequence of the open equation, never to infer conversion.

## One predicate restriction

Call a predicate X small here if it contains closed elements y₀,y₁,… such that every closed x in X satisfies x ≤ yᵢ for some i. This is a countable cofinal family. It bounds the members individually and need not itself have an upper bound in X. Every predicate contains ⊥. The total predicate is small since it contains the greatest graph value ⊤.

Fix any passing environment. Take a tag j+1 unequal to the four tags of A,B,Z,D. At this one tag allow only small predicates at universal types. Elsewhere allow all predicates. Keep the old assignments of the four type variables. The [typing lemma](../formal/FrontierResearch/Cofinal/Policy.lean) applies to every System F term with passing arguments. A compound instance supplies tag zero, which remains unrestricted. A type variable supplies the tag and predicate accepted at its binder. The substitution proof uses the very same restricted interpretation at every depth.

### Which assumptions remain valid?

Write “old” for the unrestricted test and “new” for the restricted one. At any predicate X the following transfers hold.

1. P X is unchanged. At each tag, testing the reader on the total predicate covers every closed input.
2. K X is unchanged. Old implies new by restriction and step 1. For the reverse direction take arbitrary old arguments u:Y→X and r:P Y at a tag. Use the smaller predicate Y' consisting of ⊥ and all r[i] v for every tag i and closed v. The outputs are already closed under entailment, since r is closed. These values belong to Y by step 1. For each i the closed value r[i] ⊤ bounds all r[i] v, by monotonicity. Hence Y' is small. Keep the very same tag of the hidden argument. The lower graph application takes this tag, u and r as inputs. It never receives the predicate. The same u and r pass at Y', so the new test gives the old result. No argument is changed in the graph application.
3. L X is unchanged by the first two steps. Consequently old Q X implies new Q X, so **new H X implies old H X**. The direction reverses at the arrow.
4. Old N implies new N. Any handler supplied by the new test passes the old one by step 3. Old P N also implies new P N by the reader clause.

The [Lean transfer](../formal/FrontierResearch/Cofinal/Transfer.lean) therefore covers every slot except h. If h is absent, replace its value by bottom, which passes the new test. This leaves the graph value of m unchanged. The [variable check](../formal/FrontierResearch/Cofinal/Context.lean) increments the excluded index under each term binder and leaves it fixed under type binders. By typing, m passes the new H D test.

## Why F fails

Let D be the predicate of maps from S to accessible trees. To see why the choice of one tag matters, consider any small X and closed passing maps f:X→D and g:D→X. Write c(z) for the constant function with value z. For each token u let [u] be the closed point it generates. Consider the demand

    u belongs to f(g(c([u]))) ⊥.

These positive graph observations are defined on all tokens, including those whose points fail the tree test.

**Some demand must fail.** Otherwise for every closed accessible tree z and every u in z, the inclusion [u] ≤ z and monotonicity give u in f(g(c(z))) ⊥. Thus z ≤ f(g(c(z))) ⊥. Since c(z) passes D, some yᵢ in the cofinal family bounds g(c(z)). This gives

    z ≤ f(yᵢ) ⊥.

Each tree on the right is accessible since ⊥ belongs to S. Form a marked tree z with child zero equal to ⊥ and child i+1 equal to f(yᵢ) ⊥. This tree is closed and accessible. For the i chosen by cofinality, z is included in its own child i+1. Hence z is an immediate predecessor of itself in the accessibility relation, which is impossible. This proves the [diagonal contradiction](../formal/FrontierResearch/Cofinal/Bounds.lean).

### Turning the demands into a graph value

A graph token can ask only finitely many questions. We cannot signal success of an infinite conjunction in one token. Instead take increasing finite lists of tokens covering every token. Start with the ground token. At each stage retain the list and add arrow tokens with an empty domain and any previous result, as well as tokens obtained by prefixing a previous token to the domain of a previous arrow. Induction on tokens and their lists gives coverage.

Let T₀ = ⊥ and Tₙ₊₁ = grow(Tₙ), a marked tree with Tₙ at every child. The sequence increases by inclusion. Form

    signal(f,g) = union of Tₙ over n whose list of demands succeeds.

An output token needs just one such n and the finite evidence for that list. If a demand fails at stage n, it remains in every later list. Therefore the signal is below Tₙ and is accessible. For the two identities every demand succeeds. The signal then contains a marker and its first child contains the signal itself. It is not accessible. See [Signal](../formal/FrontierResearch/Cofinal/Signal.lean).

At the fresh tag return the package body

    λf g l x. signal(f,g).

Use the positive token test for j, which is true at tag j+1 and false at every other legal tag. At a miss return bottom. This defines a [closed graph package](../formal/FrontierResearch/Cofinal/Probe.lean). On a hit the hidden predicate is small and some demand fails, so this package passes the new Q D. The graph function F evaluates this same package on the two identities at j+1. This is a calculation on graph values. The identity call need not be among the legal instantiations of the restricted test. The resulting tree at ⊥ has the nonaccessible signal as child j+1. Thus F fails the new H D. This proves the required inequality and the theorem.

## A worked example

The first map in [#81](reply-arguments.md) ignored its argument. The following reply uses it. Put u(q) = q[D] id id l' and write J for a local type.

    first(x:J) = n[D] (λ_. (p[J] x)[D] (λ_. b(a(u(q)))))
    r(q)[J] z  = q[J] first (λ_.z) (λ_ _.z)
    m(q)       = l' (r(q)) (λ_.u(q)).

The [term](../formal/FrontierResearch/Cofinal/Example.lean) uses n and p, avoids h, and retains open recovery and iteration. It therefore has no full recursor. Here is a check that the example goes beyond the earlier comparisons.

Use l' from #81, which forms the node with child i equal to r[i] ⊥ x on input x. Give n the value V that returns its handler applied to bottom at every type. For p[J] x return V if x ⊥ shows the ground token and bottom otherwise. Give b the constant value returning c(grow(⊥)). Give all remaining slots bottom. This passes at every d,t. The term first sends bottom to bottom and c([ground]) to c(grow(⊥)). Hence m distinguishes the two packages of #81 at child 2. At the same time, m agrees with F on every package ignoring its three term arguments. As in #81 this defeats finite dependence, strictness and the range bound together. [Control](../formal/FrontierResearch/Cofinal/Control.lean) verifies both facts in the same environment.

## Scope and sharpness

The [general statement](../formal/FrontierResearch/Cofinal/Exclusion.lean) also allows arbitrary earlier computations using h when their result types transfer from old to new in every assignment. The certificate `Via` closes these computations and the h-free terms under application and conversion. For example, one can first compute any value of type N using h and then use that value in an h-free function. The final reply must still have its stated type.

For any reply, in any environment copying F, the **same** h must fail the new H A test for **every** fresh tag. Otherwise the original environment would pass in full. This necessary condition cannot be dismissed. At d = t naming trees, the [pointwise reply](reply-finite.md#the-limit-and-the-combined-argument) copies F and so realizes this simultaneous failure. Its fixed final map still excludes it at another choice of S.

The remaining question is whether h can enable copies at all permitted t for a single d. The [next result](fixed-prefix.md) fixes all six earlier inputs before t varies. The argument leaves the rest of the constructor fixed. It gives no classification of every constructor at N or of arbitrary representations in the [original problem](../research/problem.md).
