# How much can one carrier remember?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721084652) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bae26806186a09e97bdbdd55fcb42273d136cb8e)

**Conditional result.** Fix G(X) = ∀Y.(∀Z.(Z→X)→Y)→Y. If G has one
closed System F [Mendler solution](../sources/mendler.md), then for
**each** closed finite type D there is a solution for the same G in
which one projection recovers a field of type D→O→P through arbitrarily
many constructor calls. Here O = ∀Z.Z and P is the [fixed test
type](global-uniform.md#a-single-finite-type-for-all-points).
The carrier can depend on D. This gives no initial solution.

## First try to break recovery

The [iterator retraction](global-uniform.md#a-retraction-into-a-finite-type-for-the-one-map-body)
recovers its image. Does the open recursion law force the whole carrier
to fit back into the least fixed point? Start with two leaves differing
only by a bit. A fold ignoring the bit merges them, even though the
original-child argument distinguishes them at their parents. Test whether
that freedom survives the exact open law with G fixed. Then try to rule
out *any* recovery through a proposed common target, independent of the fold.

## Keep the same body

Set B = D→O→P with default b₀ = λd o.o[P]. Use the [extra argument
translation](global-one-map.md#carry-an-extra-argument-through-1) on
a hypothetical solution with closed carrier T. Take constant marker
M(X) = B and n[X] = b₀. Write U = Tᵐ. The translated layer is

    F(A) = ∀Y.B→(∀Z.B→(Z→A)→Y)→Y.

Write C* : F(U)→U for the translated constructor. For
k : ∀X.B→(X→U)→(X→Y)→F(X)→Y the translated open law is

    R*[Y] v k (C* p) = k[U] b₀ id (R*[Y] v k) p.

The result marker v is free. The operand T is closed, hence compound,
so its marker is b₀. All displayed program equalities use open βη.

    (L_b q)[Y] v s = q[Y] (ΛZ.λj.s[Z] b j)
    (forget p)[Y] s = p[Y] b₀ (ΛZ.λb j.s[Z] j)
    adapt(k) = ΛX.λv i r p.k[X] i r (forget p)
    R[Y] k = R*[Y] b₀ (adapt(k)).

Thus L_b : G(A)→F(A) and forget : F(A)→G(A) satisfy
forget (L_b q) = q by term and type η. For **any** b:B, including
one computed from q, the translated law gives

    R[Y] k (C* (L_b q)) = k[U] id (R[Y] k) q.                 (1)

To read the marker use a different step. Define these closed maps first.

    π = R*[B] b₀ (ΛX.λv i r p.p[B] b₀ (ΛZ.λb j.b))
    leaf = ΛY.λs.s[O] (λo:O.o[U])
    E b = C* (L_b leaf).

Here leaf : G(U), E : B→U and π : U→B. In particular π (E b) = b.
Now choose the actual constructor and one way to use it.

    tag(q) = q[B] (ΛZ.λj.λd:D.λo:O.π (j (o[Z])) d o)
    C q = C* (L_tag(q) q)
    w t = C (ΛY.λs.s[U] (λ_:U.t)).

Equation (1) is the full G law for C,R on a free q and k.
At the displayed constant child, the tag reduces to λd o.π t d o.
Here q[B] calls its handler once, so the step for π returns this tag.
Thus π (w t) = π t on a free t. With this same π we have
**π (wⁿ (E b)) = b** for every n ≥ 0. For n > 0
these are actual C outputs. The constant choice b₀ in C would lose
the field. No definition uses itself.

## Test any proposed common target

In the [numerical model](global-map-test.md#a-necessary-test-at-every-carrier),
fix a policy allowing **all** bottom-containing candidates at tag ⊥.
Write D also for its passing graphs. All graph operations here are
represented by closed graphs. Their application is monotone with finite
support per token. Let K be any predicate on closed graphs with a raw
graph v such that x ∈ K iff v x ∈ D.
Examples are K = D with v = id, and the least fixed point J of G with
D the finite iterator I and v the [raw embedding e](global-uniform.md#a-retraction-into-a-finite-type-for-the-one-map-body).
In the latter case d sends I into J and d(e x) = x even outside J.

For each n put a b = wⁿ (E b). Typing gives b ∈ B ⇒ a b ∈ U. The
[open identity](../formal/FrontierResearch/Tags/Conversion.lean) holds
on arbitrary closed graphs, so π gives the converse. No graph h can satisfy

    h (a b) ∈ K  iff  a b ∈ U               for every closed graph b.    (2)

Indeed the [signed report N](global-uniform.md#diagonal-control) gives
N y ∈ B iff y ∉ D. The raw graph x ↦ h (a (N (v x))) would complement
K, contradicting its untyped fixed point. N is uniform in y. If a
reported one bit is absent from y, the test stalls at a finite stage.
Only a present token against a zero bit or conflicting bits give the
passing upper value. Treating every mismatch as an upper value would
break monotonicity.

For example, suppose f : U→D and g : D→U satisfy g(f t) = t on a
free t. Take K = D, h = f and decoder r = π ∘ g. Typing gives the
forward map U→K and r maps K into B. If h(a b) ∈ K then
r(h(a b)) = π(a b) = b ∈ B, so a b ∈ U. This proves (2).
The contradiction needs both directions. A map into D alone or
equality only on passing inputs does not supply them.

## Control without a finite type

The model itself has a carrier satisfying the law for which no h meets
(2). Use the least fixed point U of the monotone operation

    S ↦ {⊥} ∪ {pair(b,q) | b ∈ B, q ∈ G(S)},    pair(b,q) = λl.l b q.

Take π as first projection and E b = pair(b,⊥), using ⊥ ∈ G(U).
Use C q = pair(tag(q),q) with the same tag, interpreting compound type
operands at ⊥. For tag(q) choose B at ⊥. Its handler passes because π
sends U into B and o[Z] passes every permitted choice for Z.
Define the raw recursion by the untyped fixed point

    R[Y] k t = t (λb q.k[⊥] id (R[Y] k) q).

It is strict in t at ⊥. For any legal answer A at Y and passing k put
S = {t ∈ U | R[Y] k t ∈ A}. It contains ⊥. For b ∈ B and q ∈ G(S)
use S at tag ⊥ in k. The identity sends S into U and R[Y] k sends S
into A. Thus pair(b,q) ∈ S, so leastness gives U ⊆ S. The law holds by
application, and the same π,E,w calculation excludes (2). This U is
a predicate. No finite System F type for it is supplied.

## Checks and remaining gap

Run `python3.12 -B experiments/global-feedback/recovery.py`. The
[probe](../experiments/global-feedback/recovery.py) checks the typed
open reductions using one marked rule, including a wrong constant tag.
It tests 1,302 distinct pairs of labelled unary trees, 6,561 ordered
pairs of two-bit signed report inputs and all 8,000 monotone self-maps
of the three-bit cube. These are finite checks.

The raw control rules out deriving a common bound from the recursion law
alone. **For finite carriers the conclusion is conditional.** Proving
such a bound from finiteness would itself settle G negatively. The open
step is to find a restriction on the original finite type that survives
inserting arbitrary fields. No inverse on the whole carrier is assumed.
