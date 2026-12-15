# One input position in a private operation

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7732195970) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c7fd7f83100da1272b11874043510e0f47603f3c)

**Informal reduction.** A reader may use an operation repeatedly and
feed its outputs back as inputs. If it recovers a free variable, there
is a single written input position that can carry any new payload of
that type. The position works even when the other inputs carry different
payloads. We can prescribe the entire variable part of the encoding
there. Below this gives an equivalent test for [TLCA 17](../research/problem.md)
over arbitrary finite operation types, with only one hidden type.

## Try to break the test

Take U closed with a point a and B the Church Booleans. Put

    H(P) = P→P→B→(P→U)→U
    h x y b k = b[U] y (k x)
    r[P] g p = g p p false (λq.g p q true (λ_.a)).

Then r[U] h u = u. The second call uses the **second** input for
its answer. Yet the **first** input is the one that must carry u.
Replace the two inputs of h by f₁,f₂:P→U and send the callback value
through g₁:U→P. The answer is f₂(g₁(f₁ p)). It gives f₁ p when
f₂ ∘ g₁ = id. An arbitrary g₁ could lose p altogether.

## The general law

Let U be any closed finite System F type and H(P) any finite type
with at most P free. Assume closed terms satisfying

    h : H(U)        r : ∀P.H(P)→P→U        r[U] h u = u          (1)

at free u:U under open βη. Index the **occurrences** of P in H, with
sign reversed in arrow domains. From h form h(f,g):H(P) by the usual
structural transport, using fᵢ:P→U separately at each negative leaf
and gⱼ:U→P at each positive one. Transport an arrow by precomposing
in its domain and postcomposing in its result. Under ∀ use a fresh
type variable on both sides and abstract it again. Other variables
use identity. Identity transport is identity and successive transports
compose leaf by leaf, by induction using both η laws.

There is one fixed negative occurrence d such that

    r[P] h(f,g) p = f_d p                                        (2)

for every P,p,f,g, including open instances, provided all composites
fᵢ ∘ gⱼ are identity on a free U. Without positive leaves there are
no such conditions. In particular H must have a negative P.

### Why no other answer survives

Use fresh P,p,fᵢ,gⱼ as variables. Temporarily allow the extra steps
fᵢ(gⱼ v) → v. Ordinary term and type β together with these steps
terminate. Substitute U for P, a fresh u for p and identity for every map.
Measure a term by the maximum β reduction length of this specialization
**before** doing any reductions. This is finite by System F strong
normalization and finite branching up to renaming. Each ordinary step
still gives one step at the same position. Cancellation gives two,
id (id v′) → id v′ → v′, also under binders. The measure thus strictly
decreases. No confluence of the extra rules is needed. For the intended
maps each extra step is an actual conversion.

To observe a term of type A free of P, supply its fresh arguments π
down to an atom, using a new type variable at each ∀. Require P-free
types only for the **free** variables apart from p and the maps.
Bound variables inside the term can have arbitrary types.
Suppose that after the identity specialization the term equals a
variable y:A. Here y can be u when A=U, or an ordinary variable.

Normalize the applied term **before** specializing, with β and the
extra steps. At the result atom the head cannot be p or gⱼ. If it is
fᵢ, follow its first argument of type P, retaining the suffix after
that argument. Repeat at another f. This walk is finite by syntax.
No argument so followed has head gⱼ, since the enclosing f would
cancel it. We end at p or an ordinary variable. Under specialization,
erasing the f applications leaves this final head (u for p) with
all the retained eliminations in order. It stays neutral. Normalizing
arguments cannot erase its spine at the result atom.

Thus the head is y and the spine specializes to π exactly. In
particular **every type operand** on it was already the indicated
fresh variable. An operand mentioning P would become U or a type
containing U, never one of these fresh variables. But a spine starting
at a P-free type cannot reach P using only P-free type arguments,
by induction on eliminations. Hence if we followed any f the next
head must have been p. An ordinary variable or another f after its
first argument would have had to reach P from a P-free type.

The observed head before specialization was therefore y itself for
ordinary y, or fᵢ p for y=u. Each remaining term operand has the
P-free type of the corresponding fresh argument of π and specializes
to that argument. Apply the ordinary-variable case recursively to
these operands. Their types are strictly smaller than A since the
only instantiations on π substitute fresh atoms. Abstract π and use
η. This proves the assertion for ordinary y by induction and the
u case by the same argument. Applying it to (1) gives (2). The
index is fixed before choosing the actual maps.

The head walk inspects only terms at atoms, never the body of a
binder. The recursive calls inspect operands of the outer spine in
the same context, adding only fresh P-free observations. For
H(P)=(U→P)→P→U and h=id, the transport λa x.f₁(a(f₂ x)) binds
a:U→P and x:P. With r[P] k p=k (λ_.p) p both binders disappear
before the head test and the result is f₁ p.

The proof needs no closed inhabitant of U. The first example used a
point for convenience.

## An exact test at a single leaf

Write Hᵈ(Q) for H(Q) with just leaf d replaced by Q→Q. Define
I(t):Hᵈ(U) by transporting h at that one leaf with λm:U→U.m t,
using identity everywhere else. For the given h, existence of r
in (1) is equivalent to existence of a negative d and a closed

    D : ∀Q.Q→Hᵈ(Q)→U            D[U] a (I(t)) = t              (3)

with **independent** free a,t:U.

For necessity use r at P=Q→Q with p=id. Turn v:Hᵈ(Q) into H(P)
using identity at d, m↦m a at the other negative leaves and constant
functions z↦λ_.z at positive ones. In the composite at Q=U,
all fᵢ ∘ gⱼ equal identity. Formula (2) gives id t. More generally
we can use separate free aᵢ at the other leaves. Conversely, given
g:H(P) and p:P use D[P] p on g transported at just d by m↦m p.
At g=h, P=U this is (3) with a=t=p.

The same d carries free functions j:X→U. Replace Q→Q above by
(X→Q)→Q, insert j by m↦m j, and use m↦m(λ_.a) at unselected
negative leaves. On input x:X take p=λk.k x. The same calculation
gives j x. Only the distinguished substitution depends on j.

As a size check take T=∃Z P.(Z→P),H(P), with one Church eliminator
for all fields. If (1) holds at U=T, even ∀A.(T→A)→A retracts
into V=∃Q.Q,Hᵈ(Q). At answer A send w to

    ΛA.λk.w[A] (λt.k[T] t (I(t))).

Decode v at A,l by v[A] (ΛQ.λa b.l(D[Q] a b)). This gives w by (3)
and η. V removes one ∀ and replaces Z→P by Q, adding just the
arrow and leaf in Hᵈ. It has one fewer syntax node than T. There is
no claim that V satisfies (1). Iterating this reduction remains open.

A full solution would give such an H. Use the positive body
F(S)=∃Z P.(Z→P),(P→S), take a split e:F(S)→S, d:S→F(S)
at its carrier S, and put H(P)=P→S. Postcomposition in the last
field gives F its action on maps, preserving identity by η as for G
below. Then T=F(S), h=e and r[P] g p=d(g p) work. Conversely (1)
at T gives a [one-map encoder](global-one-map.md) by packing
X,T,j,h. On opening Z,P,f,g return the package at Z with map
λz.r[P] g (f z).

## Why the test covers all carriers

It suffices to take

    U = ∃P.H(P) = ∀A.(∀P.H(P)→A)→A.

Existence of a finite H, closed h and (3) at this U is equivalent to
the full [one-map problem](global-one-map.md), hence to the working
Mendler question. H must be given finitely before U is formed.
Writing H(P)=P→U with U this very existential is circular.

Indeed the full solution gives a split e:G(S)→S, d:S→G(S) for
G(S)=∃X.X→S, by the [recursor argument](global-one-map.md#necessity).
Choose H(P)=P→S. Now U=G(S), h=e and r[P] g p=d(g p) give (1).

Conversely, from (3) obtain (1). [Mark every ∀](global-one-map.md#carry-an-extra-argument-through-1)
with an argument of type G of the bound variable. The default L(B)
is a package at O=∀A.A with map λo:O.o[B]. Write † for the translation
and V=U†. Since U is compound, the translated identity is

    r†[V] L(V) h† t = t                     (free t:V).

For any m:G(P), let G(f) m postcompose its map with f, forwarding
the answer and hidden type unchanged. Then G(id) m = m on free m
by η. Define

    E w[A] b k = k[V] w h†
    D₀ v[A] s = v[A] L(A) (ΛP.λm g.(G(r†[P] L(P) g) m)[A] s).

These are closed E:G(V)→V and D₀:V→G(V). Their composite is G(id)
on a **free** w. The hidden X and its map travel together as w,
without a separate Z field in U.

## Checks and gap

[Probe](../experiments/global-feedback/reflection.py) with
`python3.12 -B experiments/global-feedback/reflection.py`. It compares
symbolic cancellations with direct open reductions for 68 readers at
each of I=∀A.A→A and G(I), tests the converse and the smaller package,
and breaks the cancellation law on purpose. It also checks an empty
U and a failure from using P as a type argument. At U=I the latter
returns u[I] u, which passes at identity but fails on free u. The
last two reductions above leave the unknown maps free.

A [previous test](global-observer.md#proof-by-changing-names) raised
a question about successive private choices. The script checks P=X,
Q=P→P. Fully substitute the supplier's choices first. A client typed
under independent P,Q can then take independent new witnesses. If the
client actually sees P→P, both occurrences belong to P in the field
graph. Applying an opaque Q as a function fails typing. With the
arrow visible the application can return the original function.

Lean 4.33.1 via `lake env lean --stdin` in `formal/` checked that a
typed elimination spine with P-free type operands cannot reach P from
a P-free start. It uses F17.Has with all type arguments allowed subject
to that freshness condition. The axiom report listed propext and
Quot.sound. The head argument and the equivalence are informal.

We still need one finite H satisfying (3) at U=∃P.H(P), or a
proof excluding every such H. Only one fixed evaluation at one negative
occurrence may depend on t. Internal cancellations can reuse that
same position. Treating it as an input used only once would lose
the repeated-call example in the probe.
