# Testing the package at arbitrary types

14 December 2026 · 17-AV · [Issue 79](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/79) · [Base c9f0d00](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c9f0d00277eb6715465220ce2fe68371fc9d1109)

**Result.** Keep the [constructor Cₘ and context ΓD](reply-functions.md#statement) for P X = ∀Z.Z→X. There is no closed R at the required recursion type satisfying

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p

if the typed reply m:H D converts to λq.q[E] f g l at **any** type E. This includes types containing D. The three argument expressions may use q arbitrarily often. The step, result type and input are free. We prove a more general semantic criterion below. The surrounding terms, including the location of the indirect request, are fixed.

## A different handler

The [previous tag test](reply-functions.md#second-case) compares the lower tag of D to zero. A compound type has tag zero. To cover it we change the value that the lower handler would have to equal.

At a private hit choose the lower predicate D = S→trees as [before](layered.md#the-upper-test). Write c(w) for a package that returns w at every tag and every argument. Define

    read(q) = q[0] id id ⊥
    G(q)(x) = grow(read(q) x).

The old reader passes Q D→D. Adding a node above an accessible child preserves accessibility, so G passes too. Graph application and adding a node require only finite input evidence per output token. Thus G is a closed graph value. At the bottom package, G(⊥)(⊥) = grow(⊥) ≠ ⊥, since even the bottom tree cannot equal its own extension.

The [generalized policy](../formal/FrontierResearch/Layered/Admission.lean) accepts any fixed nonbottom closed handler passing at all private choices. At marker 1, require the upper candidate to contain every value different from that handler. Each probe fails at its own marker by copying the passing lower handler itself. At N the other alternative is the actual upper output of Cₘ. The [constructor calculation](../formal/FrontierResearch/Layered/Exclusion.lean) therefore works unchanged once we prove that the actual lower m differs from G on every private hit. As before, the description d for A must differ from S⁺, the description of S→trees. This keeps the direct call silent. Admission of the output comes before upper substitution and the [recorded step](layered.md#use-the-open-equation).

## Two sufficient conditions

One may choose a different case in each passing lower environment at a hit.

1. **Strictness.** If m(⊥) = ⊥, it differs from G. In particular, the bottom package returns bottom when given any tag, then any arguments. Soundness of raw βη conversion gives the claimed result for every λq.q[E] f g l. Here S can be the description d itself.
2. **Range.** Suppose a fixed closed map b takes passing arguments of S to D. For each closed passing w in D suppose m(c(w)) = b(v) for some closed passing v in S. Set w(x) = b(x) x. This passes D and is a closed graph function. Choose v for this w. If m = G, then

       w(v) = b(v) v = G(c(w)) v = grow(w(v)).

   The tree w(v) is accessible, a contradiction. The node is added by G. There is no node in the definition of w.

This also proves the [earlier fixed-map theorem](reply-functions.md#first-case). For e:T(A)→D take S = A→T(A) and b(v) = e(v ⊥). As there, v can be constant with value u(c(w)). See [Handler](../formal/FrontierResearch/ReplyGrowth/Handler.lean), [Cases](../formal/FrontierResearch/ReplyGrowth/Cases.lean) and [Package](../formal/FrontierResearch/ReplyGrowth/Package.lean).

## Worked example

Use the compound type E = P D. Write I for the identity on D. Take

    f(r)   = r[D→D] I
    g(d)   = ΛX.λx:X.d
    l(r,t) = r[D→D] I
    m(q)   = q[P D] f g l.

The first r has type P D and the second P(P D). Hence f:E→D, g:D→E and l:L E. This constructor still recovers its original open input and iterates. The [checked example](../formal/FrontierResearch/ReplyGrowth/Examples.lean) satisfies neither hypothesis of #78. It returns w on every constant package c(w), excluding every earlier factorization. It is also inequivalent to every direct call at D. A graph package that reports its type tag returns zero here and tag 1 at D. More generally this inequivalence holds for every E syntactically different from D by setting all other variable tags to zero.

## A limit of constant packages

No test using only the values on constant packages can establish the required inequality for every typed reply. Use the **same term** for every test. In ΓD let l':L D be the local operation and put

    d(q) = q[D] id id l'
    m*(q) = l' (ΛZ.λz:Z.d(q)) (λk:K D.d(q)).

For any proposed lower test h passing at the private choices, use the lower semantic value

    l'(r,s) = h(c(s ⊥)).

This passes L D. The bottom iterator passes K D, so s ⊥ belongs to D. Every other term slot can have bottom value. Use tag 1 for D. For every closed w, including those outside D, the result of d(c(w)) is w. Thus m*(c(w)) = h(c(w)). This is a single environment for all w, chosen after h.

In particular for h = G, the bottom package is itself c(⊥) and the reply is nonstrict. It cannot satisfy the range condition either, since that condition would transfer to G on all passing constants. [Limit](../formal/FrontierResearch/ReplyGrowth/Limit.lean) checks both failures and the quantifier order. These facts concern a method of testing equality. They do not give m* = G on arbitrary packages or produce a recursor.

The tempting expression q[B] f g l using the outer variables fails the type check. In ΓD the original f and g connect B with A, whereas q needs maps connecting B with D. The two type variables remain different in the syntax. The next test should use a nonconstant package at a tag the reply cannot obtain.
