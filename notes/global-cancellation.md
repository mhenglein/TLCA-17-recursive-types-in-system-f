# Cancelling a hidden type and a shared input

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7727403958) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b3f9f855063516f3be5cc59841bf347581a4ec28)

**Informal theorem.** Write U ≤ V for a pair of closed System F maps
e:U→V and d:V→U with d(e u) =βη u on a free u. For arbitrary finite
closed types, including empty ones,

    G(U) ≤ G(V)    iff    U ≤ V       where G(U) = ∀Y.(∀X.(X→U)→Y)→Y.

Even recovery only on constructed packages suffices in the forward
direction. Several maps with a common input still require one of the
maps to carry U when U has a closed inhabitant. We also treat result
types depending on the bound variables below.

## First try to break cancellation

Put O = ∀Z.Z and I = ∀Z.Z→Z with identity i:I. For Church pairs write
D×E = ∀A.(D→E→A)→A. The type I cannot retract into O×I. A forward
map would give a closed inhabitant of O by applying it to i and
taking the first projection. Yet

    O→I  ≤  O→(O×I)
    P j o = ⟨o,j o⟩                     R g o = π₂(g o).

This works on a free j. Dropping a common **fixed** input is invalid.
The variable used below stays fresh until the last step.

## Recovering a common input

Let V₁,…,Vₙ be finite closed types, n ≥ 1. Suppose we have terms
depending only on the free type X

    Pₗ : (X→U)→X→Vₗ                  R : (X→V₁)→…→(X→Vₙ)→X→U
    R (P₁ j) … (Pₙ j) x =βη j x                                      (1)

on free j:X→U and x:X. For n = 1 we prove U ≤ V₁. For arbitrary n
assume also a closed u₀:U. We prove U ≤ Vₗ for some l.

Introduce the result path π of U. At each universal use a fresh type
variable, at each arrow a fresh term variable of the domain, continuing
to the atomic result. These variables are independent of X.

Apply R g₁ … gₙ x to π. Follow the [single call proof](global-routing.md#test-the-dynamic-copies-separately).
Whenever evaluation reaches a head gₗ, replace that occurrence alone
by Pₗ jᵣ with a fresh jᵣ:X→U. The term has atomic type throughout.
Identifying all jᵣ with j and every gₗ with Pₗ j maps β steps to β
steps and replacements to equality. Two replacements cannot be
consecutive since the Pₗ are term closed. Therefore evaluation stops.

A fixed head x or π-variable would persist after identification,
contrary to (1). So the head is jᵣ for one call r. Replace **every**
remaining gₗ by Pₗ j₀ for one further fresh variable j₀. Normalize.
Identifying free variables creates no β or η redex. By (1) this
normal form is jᵣ x·π up to η on arguments. In particular the first
argument is x.

Just before call r the term was gₗ b·σ with b:X. Its arguments do
not use jᵣ. In b,σ replace all gᵢ by Pᵢ j₀. Specialize every later
jᵢ to j₀ in the suffix after call r. Each later replacement becomes
equality. Expressions b,σ can still contain maps jᵢ from earlier
calls. Keep these variables free for now. We have

    (Pₗ jᵣ b)·σ =βη jᵣ x·π.                                         (2)

**Why b must normalize to x.** Its normal form m is neutral at the
atomic type X. Use new X′, j′:X′→U and w:X′. Form

    (Pₗ[X′] j′ w)·σ

where [X′] means renaming the type parameter of Pₗ. This is well
typed because Vₗ is independent of X. Take its β-normal form first.
Now identify X′ with X, j′ with jᵣ and replace w by m. This creates
no β redex. In particular w was atomic and m is neutral. The overall
result is atomic, so η shortening cannot change its head. By (2)
this head is jᵣ. It must come from j′, since m and σ do not mention
jᵣ. The first argument of j′ is neutral of type X′. It must become
x, a bare variable. Any head other than w either stays the same
or changes from j′ to jᵣ. In particular an earlier map applied
to arguments cannot disappear. The types X and X′ are distinct,
so x cannot be this argument.
So the head must be w. Because X′ is atomic, w takes no arguments.
Hence m = x.

Set X = I, x = i, jᵣ = λ_.u. Encode u by Pₗ[I] (λ_.u) i. Decode v
by introducing π around v·σ with those substitutions, replacing
j₀ and **every earlier** jᵢ still present by λ_.u₀. All later ones
have already become j₀. In the single-field case use
u₀(v) = R[I] (λ_.v) i instead. This uses v in the decoder alone
and needs no closed U. Equation (2) and η at π give u. The substitutions
for those other maps are allowed to depend on the encoded value since
the equation holds with them free.

## Remove a whole package

Write S_U(Y) = ∀X.(X→U)→Y and use the shared package

    K(A) = ∀Z.(Z→V₁)→…→(Z→Vₙ)→A          D = ∀A.K(A)→A.

Suppose closed c:∀X.(X→U)→D and d:D→G(U) satisfy

    d(c[X] j)[Y] s =βη s[X] j                  s:S_U(Y).             (3)

By [one call](global-routing.md) we can replace d by a decoder
d′ t[Y] s = t[A] h·ρ, where
A depends at most on Y, h:K(A) and ρ uses only Y,s. In particular ρ
may eliminate a large compound A. Compare the following two normal
forms with B,k and Z,g₁,…,gₙ fresh respectively.

    c[X] j[B] k = k[C] f₁ … fₙ               k:K(B)
    h[Z] g₁ … gₙ·ρ = s[E] q                  gₗ:Z→Vₗ.

The first head cannot be j, since no X is available. To see this,
substitute X=O, j=λo.o[U], B=I, k the constant i handler. An X
argument would give a closed O. For the second form use Z=O,
gₗ=λo.o[Vₗ], Y=I and s the constant i handler. No Z is available.
The only remaining heads are the displayed ones, with exactly those
eliminations since B,Y are atomic.

Substitute B=A,k=h into the first form and then specialize the second.
The head s persists, so E[C[A/B]/Z] = X as types. Since E uses only
Z,Y and C uses only X,B, while A has no X, this forces E=Z and C=X.
Consequently (3) gives

    q[X/Z, fₗ[A/B,h/k] / gₗ] =βη j.

Now take Y=I and s the constant i handler. Abstract j in each
specialized fₗ to obtain Pₗ. Abstract the gₗ in the specialized
q[X/Z] to obtain R. This is (1). No equality on an arbitrary
variable of type D was needed.

For n = 1, a retraction G(U) ≤ G(V) gives (3) by encoding
ΛY.λs.s[X] j. Conversely lift each map a:U→V by

    G(a) p[Y] k = p[Y] (ΛZ.λj.k[Z] (a ∘ j)).

Lifting a retraction gives a retraction by both η rules on the free
package. This proves cancellation. For several fields and inhabited
U we have shown U ≤ Vₗ for some l. Also each Vᵢ is inhabited by
Pᵢ[I] (λ_.u₀) i. Conversely these two conditions suffice for (3),
and even for G(U) ≤ D. Map the selected field in both directions as
above, using constant maps at the remaining fields and ignoring them
on decoding.

## What happens to large type arguments?

Allow each Vₗ to depend on A, still independent of Z. Under (3)
alone the same argument works with Vₗ(A(I)) in place of Vₗ. But for
a full retraction e:G(U)→D, d:D→G(U) we can **force A=Y**.

Indeed in d t[Y] s follow the same head proof with replacements
t ↦ e wᵣ for fresh wᵣ:G(U). After identification the normal form
is w[Y] s, so the head must be wᵣ. Replace all residual t by e w₀
with w₀ a further fresh variable before normalizing. Identification
again preserves normality. Keeping only wᵣ and using the closed
package ΛB.λk.k[O] (λo.o[U]) for all other variables of this type
gives a single call

    (e w)[A] h·ρ =βη w[Y] s.

In e w[B] k the head is w or k. A k head is impossible. In that
case the second normal form above would still expose s after
substitution, irrespective of its arguments. Thus the head is w.
Its first operand can use only B and must become Y. It is B itself,
A=Y and there are no further eliminations in ρ, since the call with h already has
result Y. Now use c[X] j = e (ΛB.λk.k[X] j) in (3) with this call.

Instead of choosing I, leave Y free and use an extra y:Y for the
constant s handler. The common-input proof is unchanged with Y,y
in scope. A y head cannot become jᵣ. We obtain U ≤ Vₗ(Y) in that
context for some l, subject to the same inhabitance condition. In
particular Vₗ is a proper part of D with its answer variable open.
No large type substituted by the decoder is left in that part.

## Consequences for the global question

At constant fields, if D itself solves (3) with U = D then D is
inhabited by c[O] (λo.o[D]). We have D ≤ Vₗ, and G(Vₗ) ≤ D by
using the lth field and the other inhabitants. Thus G(Vₗ) ≤ Vₗ.
A strictly smaller carrier solves the [one-map law](global-one-map.md).
In particular no smallest solution has this shared-package form,
for any number or complexity of the closed fields.

## A smaller carrier when the fields depend on A

Suppose **G(D) ≤ D** with Vₗ(A) as above. By the previous proof
D ≤ Vₗ(Y) for one l in context Y,y:Y. Also every Vᵢ(Y) has a term
there, using Pᵢ[I] and a closed inhabitant of D. This does not give
maps Vₗ(I)→Vₗ(A) for arbitrary A. Instead change the carrier.

Use the [extra argument translation](global-one-map.md#carry-an-extra-argument-through-1)
with the following raw template and default.

    M(A) = ((I→A)→(A→I)→A)→A→A          none_A f a = a
    Wᵢ(A) = Vᵢᵐ(A)                       W = Wₗ(I)
    K′(A) = ∀Z.M(Z)→(Z→W₁(A))→…→(Z→Wₙ(A))→A
    Dᵐ = ∀A.M(A)→K′(A)→A.

Translate the retraction **before** specializing Y. Then set Y=I,
its extra argument to none_I and y=i. This gives Dᵐ ≤ W on a free
variable. Translating the inhabitants likewise gives bᵢ(A,a):Wᵢ(A)
in A,a:A, supplying none_A for the extra argument of A.

Given f:I→A, g:A→I, transport W to Wₗ(A) by L(f,g), using f at
the variable, reversing the pair on arrow inputs, and proceeding
under universals with identity on their bound variables. If g ∘ f = id,
then L(g,f) ∘ L(f,g) = id by induction. Explicitly, writing + for
the forward map at any subexpression and − for the reverse, use

    (C→E)⁺ h = E⁺ ∘ h ∘ C⁻        (C→E)⁻ h = E⁻ ∘ h ∘ C⁺
    (∀B.C)⁺ t = ΛB.C⁺(t[B])       (∀B.C)⁻ t = ΛB.C⁻(t[B]).

At an arrow the composite uses C⁻ ∘ C⁺ on the input and E⁻ ∘ E⁺
on the result. The universal case uses type η. In particular every
inserted domain M(B) uses identity on its free B and has no free
answer variable. No variance restriction is needed.

For j:X→W encode into Dᵐ by

    p[X] j[A] m k = m (λf g.k[X] none_X r₁ … rₙ) a
    a = k[O] none_O (λo.o[W₁(A)]) … (λo.o[Wₙ(A)])
    rₗ x = L(f,g) (j x)                 rᵢ x = bᵢ(A,a)  for i ≠ l.

For t:Dᵐ define q t[Y] s with s:S_W(Y) by the following choices.

    A = I×Y                 y₀ = s[O] (λo.o[W])
    f z = ⟨z,y₀⟩            g = π₁                m h a = h f g
    k[Z] n r₁ … rₙ = ⟨i,s[Z] (L(g,f) ∘ rₗ)⟩
    q t[Y] s = π₂(t[A] m k).

Since g ∘ f = id, we have q(p[X] j)[Y] s =βη s[X] j. Compose
p,q with Dᵐ ≤ W to get the one-map law at W. Measure quantifier
depth by adding one at ∀ and taking the maximum at an arrow.
Both I and the template M at a variable have depth one. Thus W
has depth at most depth(Vₗ) + 1, whereas D has depth at least
depth(Vₗ) + 2. The repeated raw template is never translated again.

This step moves from a **free package** hypothesis at D to a
**constructed package** conclusion at smaller depth. It does not
give G(W) ≤ W, so it cannot simply be iterated. The general carrier
need not have the form D either. A field that supplies a Z, or whose
result type depends on Z, can break the no-input or fresh-renaming
argument. The [TLCA question](../research/problem.md) remains open.

## Controls

Run `python3.12 -B experiments/global-feedback/cancellation.py`.
The [probe](../experiments/global-feedback/cancellation.py) checks
the fixed O counterexample. For U = I→D with D ranging over all 201
closed types of size at most seven it stores j x with a Boolean.
The decoder first reads the Boolean at h[X] x with h:I from π,
then the payload at x. The first input is neutral and differs from
x. Each of the 201 trials checks that the earlier map still occurs
in the arguments of the selected call. Using the first input for
the second call too fails the equation in every case.
The probe extracts and typechecks both maps and checks their composite
on a variable. Five further tests store the Boolean separately.

For each case a package decoder using A=Y works even on a free
package. Giving A up to sixteen extra I arguments and supplying i
for them works on constructed packages only. Four further cases
use the field (A→A)×U with both signs of A. The same distinction
holds. The tests compare open normal forms and separately evaluate
the constructed answer by [graph observation](global-reuse.md#one-finite-graph-observation).
For 184 field templates with up to six nodes, a second field A and
the raw marker above, it checks the strict depth drop and the typed
composite q(p[X] j) on free variables. It does not assume or supply
Dᵐ ≤ W in these tests. The general arguments are informal.
