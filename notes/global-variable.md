# Hidden inputs inside the result type

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7727771599) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2a8c5d0803affb39786077b64191a55bb09e6fa7)

**Informal result.** We can cancel through arbitrarily many nested
packages of the shape D below, with fields of either sign in both
bound variables. The test is exact for inhabited U. Starting from a
full split, we can also return to a **full split** at the selected type after a single translation. Its added
quantifier depth is at most two, independent of the number of layers
removed. The previous [one-layer reduction](global-cancellation.md#a-smaller-carrier-when-the-fields-depend-on-a)
only returned the constructed-package equation.

Use explicit System F [open βη](../research/problem.md). Write U ≤ T
if maps into T and back compose to the identity on a free u:U.
Allow parameters Γ of the form P,p:P with P distinct type variables.
In this note all judgments, inhabitance and retractions use only the
indicated context, uniformly in its free variables. Put
O = ∀B.B and I = ∀B.B→B with identity i:I.

    G(U) = ∀A.(∀Z.(Z→U)→A)→A
    K(A) = ∀Z.(Z→V₁(A,Z))→…→(Z→Vₙ(A,Z))→A          n ≥ 1
    D = ∀A.K(A)→A.

Each Vₗ may use Γ's types and A,Z arbitrarily. Suppose U is inhabited
in Γ. The following statements are equivalent.

1. G(U) ≤ D in Γ.
2. In Γ,A,a:A,Z,z:Z every Vₗ is inhabited and U ≤ Vₗ for some l.

## First break the forced-input test

The [earlier proof](global-cancellation.md#recovering-a-common-input)
used independence from X to show that the selected call uses x:X.
For U = I→I and V(X) = X→U take

    P j b = j          R g x h = g (h[X] x) x h.

Then R(P j) x = j x. The only call to g has first argument h[X] x,
neutral and distinct from x. The second input saves the equation.

## Why replacement is enough

Assume equation (1) of the earlier proof with Vₗ(X) now arbitrary. Applying R to
the fresh arguments π of U down to an atom still selects one call.
The [dynamic substitution argument](global-cancellation.md#recovering-a-common-input)
through (2) uses only that X is fresh for U. It gives

    (Pₗ jᵣ b)·σ = jᵣ x·π,

where b:X and σ do not mention the selected map jᵣ. Work in the same
context, with y:Y also allowed in Γ. No parameter variable can head the
final result in place of jᵣ.

Replace b by a fresh w:X, keeping the **same** X, Vₗ and σ. There is
no retyping at X′. Normalize **before** substituting the normal
form m of b for w. This last substitution preserves β-normal η-short
form. The inserted m is neutral at an atom. No final argument can
become an enclosing bound variable since binders are fresh for m.
No old bound occurrence disappears. So the substituted form is literally
the right side jᵣ x·π. A surviving occurrence of w gives a subterm m:X
in **this normal form**, irrespective of the original σ. The head jᵣ
has type X→U, the initial application has type U, and all later prefix
types and arguments come from U and π, both independent of X. So x
is the only possible such subterm. If w occurred then
m was x. If w did not occur its replacement is immaterial.
In both cases the equation holds with b replaced by x.

Keep X,x free. Encode u by Pₗ (λ_.u) x. Decode by introducing π around
the selected stack v·σ with **all** residual map variables specialized
to constant functions returning a fixed inhabitant of U. Thus U ≤ Vₗ(X)
in this context. Each other Vⱼ(X) is inhabited by Pⱼ applied to the
same constant map and x. No renaming of X inside the result type occurs.

## The equivalence

Take e:G(U)→D and d:D→G(U) with d(e w)=w. As in the [free package
argument](global-cancellation.md#what-happens-to-large-type-arguments)
we may change the decoder to a single call at a type B depending
only on the ambient types and Y.

    (e w)[B] h·ρ = w[Y] s               s:∀X.(X→U)→Y.

Here h:K(B), and B,h,ρ do not mention w. This uses the single head
call, with the other calls given a closed package at O. For fresh Z
and gₗ:Z→Vₗ(B,Z), the head of h[Z] g₁ … gₙ·ρ must be s. No Z is
available. Otherwise set Z=O, gₗ=λo.o[Vₗ(B,O)], Y=I, s constantly i
and the ambient parameters to I,i. This would inhabit O. Ambient
term heads cannot end in Y either.

Therefore the normal head of e w[A] k is w. A k head would still
expose s after substitution. The first operand of w must become Y
and uses only A and ambient types, so it is A, B=Y and ρ is empty.

Now use c[X] j = e (ΛR.λl.l[X] j). As in the [package proof](global-cancellation.md#remove-a-whole-package),

    c[X] j[A] k = k[C] f₁ … fₙ             h[Z] g₁ … gₙ = s[E] q.

The same substitution at X=O rules out a j head. Comparing type
operands forces E=Z and C=X. Thus substituting A=Y,k=h in the fₗ
and then Z=X,gₗ=fₗ in q yields j. With s constantly y:Y we have
exactly the maps Pₗ,R of the common-input test. This proves 2.

Conversely let F,G₀ be the two maps for field l and bⱼ the other
inhabitants. For k:K(A) let a=k[O] (λo.o[V₁(A,O)]) … (λo.o[Vₙ(A,O)]).
For s:∀Z.(Z→U)→Y let y=s[O] (λo.o[U]). Use

    e w[A] k = w[A] (ΛZ.λj.k[Z] f₁ … fₙ)
    fₗ z = F(A,a,Z,z) (j z)               fⱼ z = bⱼ(A,a,Z,z)
    d t[Y] s = t[Y] (ΛZ.λg₁ … gₙ.s[Z] (λz.G₀(Y,y,Z,z) (gₗ z))).

The two seeds a and y need not agree. Give the seed parameter in G₀(a)(F(a) u)
separate free names, one per map, keeping z fixed. Normalize first.
Identifying those names preserves normal form, so the separate result
already normalizes to u. This justifies arbitrary seeds after substitution.
Consequently d(e w)=w by both η rules, even for a free package.

If U=D and G(D) ≤ D in the empty context, D is inhabited by encoding
a package at O. A selected field now admits D ≤ Vₗ, hence G(D) ≤ Vₗ.
If Vₗ is again a package, repeat the equivalence with **the same D**
as payload and two more ambient parameters. This gives a path,
choosing one field at each level and keeping inhabitants of all its
siblings. No marker has been inserted so far.

## Return to the full split

Stop after any r ≥ 1 selections at a type V. Use the [translation
with extra arguments](global-one-map.md#carry-an-extra-argument-through-1)
once, inserting two raw arguments at every ∀B, in this order.

    N(B) = ∀R.((I→B)→(B→I)→B→R)→R→R             G(B)
    some(f,g,b)[R] h t = h f g b               none[R] h t = t
    leaf_B = ΛR.λh.h[O] (λo.o[B]).

Use none,leaf for compounds and forward both arguments at variables.
The same simultaneous type substitution and two term η steps at type
η prove preservation. Write † for this translation. Set all earlier
ambient types to raw I, their elements to i and their extra arguments
to the defaults. The selected retraction gives D† ≤ W, where W is
V† at these choices. The translated inhabitants of sibling fields
are also available with earlier parameters fixed this way, the
current two parameters open, and their extra arguments set to defaults.

We have I ≤ D†. Encode b:I by ΛA.λm p k.b[A] a, where a is the call
of k at O with default markers and abort maps, as displayed below.
Decode at A with defaults and the handler returning a fresh x:A
constantly, introducing A,x around the result. The round trip is
ΛA.λx.b[A] x. Fix ι:I→W and π:W→I with π ι = id by composition.

### One layer, two uses

At any selected package with earlier parameters fixed, its translation
has type

    T = ∀A.N(A)→G(A)→K′(A)→A
    K′(A) = ∀Z.N(Z)→G(Z)→(Z→F₁(A,Z))→…→(Z→Fₙ(A,Z))→A.

Here Fⱼ is the translated field. Suppose we have a split
E:W→Fₗ(I,I), L:Fₗ(I,I)→W. We show **both W ≤ T and G(W) ≤ T**.
At the deepest package E,L are identities. The first result supplies
the hypothesis one layer further out. Use the second at the root.

Given f:I→A, g:A→I and u:I→Z, v:Z→I, write + and − for simultaneous
transport between Fₗ(I,I) and Fₗ(A,Z). Use f,g and u,v at the two
variables respectively. At arrows reverse the pair on the domain,
under ∀ keep the bound variable fixed. If gf=vu=id then − ∘ + = id
by the [two-sign induction](global-cancellation.md#a-smaller-carrier-when-the-fields-depend-on-a).

Choose P=W or P=G(W). In both cases the hidden type for the call
of k is W. For input d:P use the following pair of arguments.

    P=W       b=d       p=leaf_W
    P=G(W)    b=ι i     p=d.

Encode d at A,m,p₀,k by

    a = k[O] none leaf_O (λo.o[F₁(A,O)]) … (λo.o[Fₙ(A,O)])
    m[A] (λf g a′. k[W] (some(ι,π,b)) p r₁ … rₙ) a
    rₗ z = + (E z)               with u=ι, v=π
    rⱼ z = siblingⱼ(A,a,W,z)      for j ≠ l.

Decode t:T with A = I×P, choosing d₀ = ι i or leaf_W respectively.
Use Church pairs with their usual projections. Take f b = ⟨b,d₀⟩,
g = fst and a₀ = ⟨i,d₀⟩. Return

    snd (t[A] (some(f,g,a₀)) leaf_A k)
    k[Z] n p r₁ … rₙ = n[A] (λu v b.⟨i,answer⟩) a₀
    back z = L (− (rₗ z))
    answer = back b             for P=W
           = G(back) p          for P=G(W).

At the encoded value back is the identity on W. Thus the first
answer is d, and the second is G(id) d = d by open βη. The latter
transports the free package intact. Projecting a packaged **answer**
after first instantiating d at I×P would lose this equation.

Consequently G(W) ≤ D† ≤ W. Count quantifier nesting by maximum at
arrows. Both inserted types at a variable have depth two and raw I
has depth one. Each selection removed two enclosing quantifiers. Thus

    depth(W) ≤ depth(V) + 2 ≤ depth(D) − 2r + 2.

Two successive package layers therefore give strict descent **for
the same full split property**. At one layer the bound can tie.
All r choices happen **before** translation. W need not have shape D.
For example, the new arguments at a translated binder can be used
without a Z. Thus this does not give unlimited iteration on W or a
reduction for arbitrary carriers. Can we extract a smaller type without
the condition that every field first needs a Z?

## Controls

Run `python3.12 -B experiments/global-feedback/variable.py`.
The [probe](../experiments/global-feedback/variable.py) runs the first
example with U = I→C for all 201 closed C of size at most seven. It
changes the ignored input and separately breaks the live input.
For each C it checks the converse with payload C, fields A×(Z×C)
and A, and a free package. This direction needs no closed C term.

A separate test checks I ≤ D†. For 126 shapes H(A,Z) of size at
most five the probe uses the field (H→H)→A beside A. It builds
I ≤ W directly and checks G(W) ≤ T on a free variable, with the
depth bound. In 13 cases it also checks W ≤ T at the inner layer
and G(W) ≤ T at an outer layer, using both outer variables in H.
Replacing the outer `some` by `none` breaks each of these composites.
These tests supply no D† ≤ W. That premise needs the hypothesized
split at D. The general proof is informal.
