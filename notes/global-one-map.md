# One hidden type and one map

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d845fa39a596573e628dff8796eea89bc2455153)

**Proposed equivalence.** For the [Mendler recursor](../sources/mendler.md)
in the [working interpretation](../research/problem.md), it suffices to
find a finite closed System F type T and two closed terms c,d satisfying

    G(T) = ∀Y.(∀X.(X→T)→Y)→Y
    c : ∀X.(X→T)→T             d : T→G(T)
    d (c[X] j) [Y] s =βη s[X] j.                              (1)

Here X,Y are fresh and distinct, j:X→T and s:∀Z.(Z→T)→Y are free.
The handler must get back the same type and map. Equation (1) is also
necessary. The split in the [previous test](global-feedback.md#a-uniform-test-using-the-identity)
is needed only on constructor outputs. Whether such c,d exist is open.
This is an equivalence of existence for the recursor presentation.
The construction below uses the same T,c,d for every body and builds
a new carrier V for each body. It needs no variance assumption on the
free parameters of a translated nested type.

## Necessity

Put H(X,Y) = ∀Z.((Z→X)→Y). Then G(X) = ∀Y.(H(X,Y)→Y).
The path to X enters the domain H(X,Y), then the domain Z→X,
then the result X. This gives two domain crossings. H alone is
negative in X. G is [positive](../research/problem.md#working-interpretation)
and uses the general positivity rule. Full recursion at μX.G(X)
gives a constructor e:G(T)→T and a decoder d with d(e g) = g.
Use d = recursor[G(T)] step with

    ΛX.λj r q.ΛY.λs.q[Y] (ΛZ.λf:Z→X.s[Z] (j ∘ f)).

At j = id, term and type η remove the wrappers. Take
c[X] j = e (ΛY.λs.s[X] j). This proves (1) without requiring a
decoder law outside the image of c.

## Carry an extra argument through (1)

Choose any type template M(X) with term-closed n[X]:M(X), uniformly
in X. Keep its other type parameters fresh for (1) and its proof.
Translate variables and arrows unchanged in structure and translate
∀X.B to ∀X.M(X)→Bᵐ. Insert M raw. After ΛX bind m_X:M(X).
At a type application to a variable use its m_X, including for free
variables. At a compound A use n[Aᵐ]. Translate all annotations.

By induction Bᵐ[Aᵐ/X] = (B[A/X])ᵐ up to renaming, since M is a
fixed template. This also gives typing by induction on terms. For the
term translation, substitute Aᵐ for X and the indicated argument
for m_X together. A variable operand then gets
exactly its new argument. A compound stays compound and its n
specializes by ordinary type substitution. This gives type β.
Ordinary term substitution is homomorphic with fresh witnesses,
giving term β. Term η is unchanged. Type η becomes
ΛX.λm_X.fᵐ[X] m_X and uses both η rules.
Thus with U = Tᵐ one obtains the open System F conversion

    dᵐ (cᵐ[X] m j) [Y] b h = h[X] m j,                       (2)

where m:M(X), b:M(Y), j:X→U and h:∀Z.M(Z)→(Z→U)→Y.
We can now substitute arbitrary typed terms in (2). In particular
m need not be n even when X is later specialized to U.

**Try to break it.** Fixing X = T and j = id *before* this argument
would allow T = ∀Z.Z→Z, c constant polymorphic identity, and
d t[Y] s = s[T] id. This passes the fixed test. Its translated
decoder always supplies n[U] and loses a free m. This is why (1)
uses a fresh X.

## Sufficiency

First finish translating every inner fixed point. Let Φ(Z) be the
resulting System F body, with its parameters. Keep Φ fixed while
choosing M. Define in this order, with fresh binders,

    I(Y)    = ∀Z.(Z→Y)→Φ(Z)→Y
    S       = ∀Y.I(Y)→Y
    B(X)    = ∀A.(S→X→A)→A
    K(W,Y)  = ∀Z.(Z→W)→(Z→Y)→Φ(Z)→Y
    M(X)    = ∀Y.K(B(X),Y)→Y→Y       n[X] = ΛY.λk y.y
    U       = Tᵐ                    V = B(U).

B uses Church pairs ⟨a,x⟩ = ΛA.λf.f a x with projections π₁,π₂.
For j:X→U define J(j):B(X)→V by

    J(j) p = ΛA.λf.p[A] (λa x.f a (j x)).

Then J(id) = id by βη even on a free p. Rebuilding from π₁ p,π₂ p
would fail. Now define R before C. For k:K(V,Y) and t:V put

    R[Y] k t = dᵐ (π₂ t) [Y] n[Y]
                  (ΛX.λm j.m[Y] (L(k,j)) (fallback(k,t)))
    L(k,j) = ΛZ.λi:Z→B(X).k[Z] (J(j) ∘ i)
    fallback(k,t) = (π₁ t)[Y] (ΛZ.λr:Z→Y.k[Z] (λz:Z.t) r).

Here L(k,j):K(B(X),Y) and fallback(k,t):Y. The first component
supplies this answer even when Φ has no closed values. For p:Φ(V) use

    a(p) = ΛY.λh:I(Y).h[V] (λv:V.(π₁ v)[Y] h) p
    m(p) = ΛY.λk:K(V,Y).λy:Y.k[V] id (R[Y] k) p
    C p  = ⟨a(p), cᵐ[U] m(p) id⟩.

Thus a(p):S and m(p):M(U). No definition refers to itself. Reducing
the second projection and applying (2) once at X = U gives

    R[Y] k (C p)
      = m(p)[Y] (L(k,id)) (fallback(k,C p))
      = L(k,id)[V] id (R[Y] (L(k,id))) p
      = k[V] id (R[Y] k) p.

The last line uses J(id) = id and L(k,id) = k by βη. This is the
full equation on free p,k,Y. The first projection of C p is never
needed in this reduction.

## Parameters under nested fixed points

Let θ substitute System F types for external type parameters of Φ.
Rename the recursive slot, all template binders and all bound names in
T,c,d away from the domain and range of θ. We claim, up to α,

    (MΦ,nΦ)[θ] = (M(Φ[θ]),n(Φ[θ]))
    (Tᵐ,cᵐ,dᵐ) built for Φ, then θ = the triple built for Φ[θ]
    (VΦ,CΦ,RΦ)[θ] = (V(Φ[θ]),C(Φ[θ]),R(Φ[θ])).

First, I,S,B,K,M and n use only fresh binders, fixed constructors and
raw copies of Φ instantiated at fresh variables. Substitution commutes
with these instances by freshness, proving the first line.

For the second line induct on the types and terms in T,c,d, including
their open subexpressions under binders. No original variable is in the
domain of θ. Arrows, term applications and abstractions follow on their
parts, using the first line for the extra domain at each universal and
its witness binder. At a type application the **original** operand is
the same on both sides. A variable still forwards the same bound witness.
For a compound A use the induction on A and the first line on n[Aᵐ].
Thus no case changes when θ itself inserts a compound type inside Φ.
The free witnesses in (2) stand for X and Y in the *equation*. Since
T,c,d are closed, their translations require no free witness. The
parameters of Φ are in raw insertions and acquire no witness binders.

Finally substitute into V, the pair operations, L and fallback, then
R, a, m and C in this order. The first two lines and ordinary composition
of capture-free substitutions give the third line. In particular
Φ(V)[θ] = (Φ[θ])(V[θ]). This argument never marks the substituted
parameter types a second time.

Translate the source by structural recursion, leaving System F intact.
For μZ.σ first translate its proper subexpression σ to Φ, then use V.
In the induction proving compatibility with source type substitution,
use the induction hypothesis on σ and the third line with the translated
substitution. Apply the same line for the attached operators C and R.
The other constructors commute directly. Typing now follows by induction
using the displayed types and this substitution property at type
application. Term substitution and both η rules are preserved by
freshness and term closure. This covers the full [R law](../sources/icfp99.md)
even when an outer variable occurs under another μ. It makes no separate
claim about Fold and Unfold on the same carrier.

## Test and gap

Run `python3.12 -B experiments/global-feedback/one_map.py`.
The [test](../experiments/global-feedback/one_map.py) leaves cᵐ,dᵐ opaque
and checks one instance of (2) at the head. It checks the two surrounding
conversions independently with the existing System F normalizer.
It also tests an empty body, a nested pair and a deliberately mixed
template. For μA.μZ.Pair(A,Z), the test substitutes a quantified type
for A before and after compiling the inner body, comparing the two
programs before reduction. Its closed sample c,d test substitution only
and fail (1). Whether any finite T permits (1) remains open.
