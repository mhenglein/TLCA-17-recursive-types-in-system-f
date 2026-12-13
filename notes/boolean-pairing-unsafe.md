# Unsafe type applications in a reader constructor

Issue #65, 13 December 2026. Base 6fdc1bd5c1ee7563b9f8b698e655854358b9084a.

## Route

Add a package input J X = ∀Z.(Z→X)→Z→X. Pass it through both
transports. Test the reader and the map to the empty type. For the
full rule, separate the constructor and recursor typing arguments in
C045. Check the constructor directly under the restricted policy when
no unsafe application can match the carrier. Then test the new
constructor and look for a way around the restriction. Success needs
the open law with a single recursive call, or a proof excluding it.

## Result

The [new reader](../formal/FrontierResearch/BooleanPairing/Unsafe/Example.lean)
passes. The full rule fails for an infinite family of constructors,
including one with a literal unsafe use of the carrier. The general
obstruction below applies to other carriers too. This leaves #17 open.

Write B for Church Bool, 0 for ∀A.A and define

```text
J X = ∀Z.(Z→X)→Z→X
Q A = ∀X.(X→A)→(A→X)→J X→B→A
H A = Q A→A
T   = ∀A.H A→A
```

The J input is negative in T. The first domain Z→X uses Z negatively,
so the binder fails the safety test. The only proper subtree closed
on its own is B. Lean checks both facts as outside and covered.
[C045](../research/claims/C045.md) therefore does not apply.

In the [previous reader](boolean-pairing.md), add j:J X before the bit.
Pass it unchanged when transporting a package in either direction.
For a decoder request at X, supply eval_X = ΛZ.λk:Z→X.λz:Z.k z.
At 0 use t[0] (λq:Q 0.q[0] id id eval_0 true), giving T→0.
The modified reader still recovers an open m:B→T. The conversion
proof checks the computed term against an expansion and contracts
both term and type η. No extensionality principle for System F is used.

## Which changes fail?

Fix this outer expression, with the hole of type X.

```text
λm:B→T. ΛA. λh:H A. h (ΛX. λf:X→A. λg:A→X. λj:J X. λb:B. f [hole])
```

Here f is applied to the term in the hole. Write U(q) for the
transport of q:Q X to Q A, defined by up. The two tested holes are

```text
(m b)[X] (λq:Q X. g (h U(q)))
(m b)[X] (λq:Q X. j[T] (λ_:T. g (h U(q))) (m b))
```

The second uses the actual locally bound j at T. The decoder supplies
eval_X there, which returns the old answer. [Active.lean](../formal/FrontierResearch/BooleanPairing/Unsafe/Active.lean)
checks the unsafe site, open reader and both projections.
For either encoder c, P x y = c (λb:B.b[T] x y) satisfies
D (P x y) b =βη b[T] x y by applying the reader equality at this
argument. The two closed bits select x and y.

[noSpine](../formal/FrontierResearch/BooleanPairing/Unsafe/Bound.lean)
excludes **every** well-typed filling obtained from m by any sequence
of term and type applications. Arguments may themselves use m or
unsafe instantiations. The decoder need not exist for the exclusion.
For every closed, typed r the following equation fails at fresh Y,g,m.

```text
r[Y] g (c m) =βη g[T] id_T (r[Y] g) m
```

The reason is that application of bottom to any argument gives bottom
in the structural tag model. Thus every such filling gives exactly
the same interpretation of the constructor on bottom. Bottom is a
semantic test input, with no assumption of a closed term of type B→T.

## General obstruction

[selectorsAtBottom](../formal/FrontierResearch/BooleanPairing/Unsafe/Constructor.lean)
assumes a closed carrier N whose proper independently closed subtrees
are all selectors of arbitrary arity, including zero. Assume a closed
typed constructor c into N and a closed typed recursor satisfying
Algebra.Law. Its step body and the constructor input are independent
parameters. Then every closed typed map k into N with
Diagonal.start N k = Diagonal.start N c must contain a type application
u[A] where

1. A is compound and some simultaneous closed type substitution gives N.
2. The local typing of u is ∀Z.b and Diagonal.safe 0 b fails.

This includes k = c. There is no restriction on the recursor's sites.
The conclusion also includes failure of the negative binder check
by C045. A single unsafe site in c is insufficient, as active shows.

Proof. Use the finite selector policy W and put w = start N k.
Recheck k directly under the policy adding the guard at N for w.
The Ready.after property handles the W part of instantiation. A variable
argument uses the assigned predicate. A compound argument missing N
satisfies the extra guard vacuously. At a match the receiver is safe
if k avoids the indicated sites. Diagonal.meet then combines the two
allowed enlargements by w and by Fibre.hi. They differ by distinct.
Typing at bottom now gives the guarded predicate at N for w.
Transfer that fact by equality of starts. Ready.complete allows
unrestricted recursor typing. ProperSubtree.accessible and the open
equation force a fixed point forbidden by noFix. If N is itself a
selector, C045 already contradicts the law. Otherwise the finite list
of arities below the size of N gives Ready and a fresh unguarded tag.
The underlying matchAtBottom only requires Ready and such a tag.

## Remaining test

For this T a successful constructor must change its value at bottom
away from every site-avoiding typed map. One untested hole is
j[T] (λu:T.u[X] (λq:Q X.g (h U(q)))) (m b).
The decoder's eval_X would return the original expression, but now
j heads the hole. The spine proof does not determine its value at
bottom. Neither a different value nor a successful recursion law
follows. Arbitrary constructors on T remain open.
