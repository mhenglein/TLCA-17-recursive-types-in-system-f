# One test for every closed operation of a given type

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7733725644) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/26f9fea3ea8723582286c3580ec3df0ca001795d)

**Informal equivalence.** Take any finite System F type H(P) with at
most P free. Put U = ∃P.H(P) = ∀A.(∀P.H(P)→A)→A. In the
[working interpretation](../research/problem.md), a **negative** answer
to TLCA 17 is equivalent to the following statement.

> For **every H**, there is one model as below with a choice R at
> the raw type U and a term u:U in R outside the interpretation of U.
> At this **same** R, every closed h:H(U) passes H(R).

At a type with m occurrences of the closed subtree U we can require at
most 2ᵐ choices. In particular two suffice at U itself. The model can
depend on H. This removes separate searches for interpretations that
defeat different programs. No such model construction for all H is
known independently of assuming the negative answer.

## Try to break it

Erasing information coming back from the operation can fail at every
finite function depth. Write B for Church Booleans, E₀=B, Eᵢ₊₁=Eᵢ→Eᵢ.
Use a single Church tuple of methods

    in:B→P     out:P→B     app:P→P→P     abs:(P→P)→P.

Fix n≥1. We can read **a free Eₙ at state Eₙ itself**, improving on
the [tuple of different state types](global-private.md). Let c₀:B→E₁
return a constant function, d₀:E₁→B evaluate at true. Set
cᵢ₊₁ f = cᵢ ∘ f ∘ dᵢ and dᵢ₊₁ g = dᵢ ∘ g ∘ cᵢ. Then dᵢ cᵢ=id
by induction and η. Take in and out to be the composites up and down
all n levels. With c=cₙ₋₁ and d=dₙ₋₁ take

    app a b = c (a (d b))                   abs k x = d (k (c x)).

At abstract P start with i₀=in and j₀=out. Define

    iₘ₊₁ f = abs (λx.iₘ (f (jₘ x)))        jₘ₊₁ a x = jₘ (app a (iₘ x)).

After substitution iₘ,jₘ are the composites from level m to n
and back for m≤n. Indeed at m+1 the adjacent d,c cancel, leaving
the two composites from m to n−1 acting on the arguments and results,
exactly their lifts through the arrow. So jₙ is identity. Change
P to I=∀Z.Z→Z by sending the free input w:Eₙ at all negative P
positions and returning the identity point at all positive ones.
Now j₀ is constantly out w and jₙ ignores all n arguments. This
shortcut cannot justify eliminating callbacks.

Even the **list** of available operations matters. Let E=B→B and
H(P) be the Church sum of B→P and P→P→B. Give a reader first the
left injection of i b=λ_.b, then the right injection of a v x=v(x true)
at P=E. On these branches it returns λb.a p (i b), exactly p.
Use constant false on a wrong branch. Neither supplied operation alone
can do this. In the [relation on closed terms](global-private.md#why-every-proper-subtree-fails)
assign P the total relation on E for the left injection, and for
the right injection relate every pair in {id, constant true}. The
respective injection is related to itself. In the second case a
always returns true on those arguments. A reader would relate id
to constant true at E, contradicted by application to false.
Here E is an external test payload, not the proposed U.

## Why a finite list suffices

The [single-operation test](global-reflection.md#why-the-test-covers-all-carriers)
is necessary for a full solution. We prove that even a finite list works.
Suppose closed terms h₁,…,hₙ:H(U) and r satisfy

    r : ∀P.H(P)→…→H(P)→P→U        r[U] h₁ … hₙ u = u           (1)

in open βη. With no operations a closed ∀P.P→U cannot return u.
Its normal body cannot have the atomic argument as head at the result
atom of U after fresh observations, since P is distinct. Substituting
U and u creates no term redex. Take n≥1.

### An index type C

We need two injections e₀,e₁:C→C with a common predecessor D and a
Boolean test t such that D(eᵢ y)=y and t(eᵢ y)=bitᵢ on **free** y.
Use bit₀=true, bit₁=false. Adapt the [two projections](finite-specialisation.md).

    Q(A) = ∀Z.(Z→A)→(A→Z)→Z→Z→B→A        C = ∀A.(Q(A)→A)→A
    M(f,g,q)[Z] l j x y b = f (q[Z] (g ∘ l) (j ∘ f) x y b)
    eᵢ v[A] h = h (ΛZ.λf g x₀ x₁ b.
        f (b[Z] (v[Z] (λq.g (h (M(f,g,q))))) xᵢ))
    t v = v[B] (λq.q[B] id id true false false).

Here M takes Q(Z) to Q(A) when f:Z→A,g:A→Z. A point c₀:C uses
the same outer form as e₀ with body f x₀. At fresh A, k:Q(A)→A set
W=B→A, δ x=λ_.x, π w=w true, ρ w=w false and d=v[A] k.

    a p b = b[A] (π (p[A] δ ρ d d true)) (k (M(π,δ,p)))
    D v[A] k = π (v[W] a).

The test gives bitᵢ directly. In D(eᵢ v) the first projection
selects the call to v, the second passes its argument q to k as
M(π,δ,M(δ,ρ,q)). This is q by πδ=ρδ=id and both η rules.
Thus D(eᵢ v)=v. For any K, join l,r:C→K by

    join(l,r) c = (t c)[K] (l (D c)) (r (D c)).

Precompose with e₀ or e₁ to get the original functions by η.
Nest joins to the right, leaving singletons unchanged. To select
the first item use e₀, otherwise precompose with e₁ and recurse
on the shorter list. This proves exact selection at all finite lengths.

### Preserve all four equations

Use G(X)=∃Z.Z→X, with L(X) the package at O=∀A.A carrying
λo:O.o[X]. As in the [marker translation](global-one-map.md), insert
G raw. Also use the index type C raw.

    X* = X     (A→D)* = (C→A*)→D*     (∀X.A)* = ∀X.G(X)→A*.

For each variable x:A use x:C→A*, and for each type variable X
use m_X:G(X). Translate a term at index c:C by

    xᶜ = x c                         (λx:A.v)ᶜ = λx:C→A*.vᶜ
    (s v)ᶜ = sᶜ (λb:C.vᵇ)            (ΛX.v)ᶜ = ΛX.λm_X:G(X).vᶜ
    (s[A])ᶜ = sᶜ[A*] M_A             M_X=m_X, M_compound=L(compound*).

Choose b fresh. All clauses preserve typing by induction. Type
translation commutes with substitution by induction since C is closed
and G is inserted without translation. Simultaneously substituting A*
for X and M_A for m_X gives the translation after type substitution.
Indeed the operand X gets M_A, other variables retain their witnesses,
and compound operands stay compound with L specializing to the new
default. Term substitution replaces x by λb.vᵇ at **all** indices.
At x itself this reduces to vᶜ. At an application the induction
hypothesis is used again at the fresh b. Other binders use freshness.
These facts give both β laws. Term η translates to λx.sᶜ (λb.x b)
and type η to ΛX.λm_X.sᶜ[X] m_X. Both contract. Supplying λ_.x c
in the first case or the default in the second would fail.

Put V=U*, K(P)=C→H*(P) and pack the functions λb.hᵢᵇ into k₀:K(V)
by join. Here H*(P) translates H leaving P free, and H*(V) substitutes
V afterwards. Write kᵢ for the ith selection of k:K(P). Then

    V = ∀A.G(A)→(C→∀P.G(P)→K(P)→A)→A
    R[P] k p = rᶜ⁰[P] L(P) k₁ … kₙ (λ_.p)
    E w[A] b l = (l c₀)[V] w k₀
    D₀ v[A] s = v[A] L(A) (λ_:C.ΛP.λm g.(G(R[P] g) m)[A] s).

Here rᶜ⁰ means translation at c₀. Each selected input of k₀ is
λb.hᵢᵇ **as a function**, even at fresh indices introduced later.
Translate (1) at c₀. Since U is compound its marker is L(V).
Substitute λ_.v for the translated u:C→V. This gives R[V] k₀ v=v.
So E:G(V)→V and D₀:V→G(V) compose to G(id) on a free w. The
action of G postcomposes its hidden map, hence G(id) w=w by η.
This [suffices for the full problem](global-one-map.md#sufficiency).

## One simultaneous obstruction

Here are the precise allowed models. A tree of worlds carries System F
contexts on its nodes. Extensions keep the old declarations and add
fresh variables. Distinct nodes can carry the same context. At a raw
type A in a world take terms there modulo βη. A candidate is a set
of these classes at **each** descendant including this node, persistent
under weakening. A menu at A admits a nonempty family of candidates,
whose restrictions stay admitted at descendants.

A type variable receives a raw type and an admitted candidate there.
An arrow tests every passing argument at every descendant. A universal
tests every raw type and every admitted choice for it at every descendant.
Require the interpretations of every type expression on admitted
assignments to be admitted at the resulting raw type. These clauses
commute with restriction since they test the entire future. Substitution
of types commutes with interpretation by induction, using the chosen
interpretation of the substituted expression. Typing then implies
passage under passing substitutions. Applications use the current node
and abstractions use arbitrary descendants, weakening earlier assignments.

If (1) holds and R at U accepts u and all hᵢ pass H(R), typing of r
forces the interpretation of U to accept u. This contradicts the proposed
obstruction. We give the converse in detail.

Suppose no finite list works for this H. Use right root context u:U.
Label this node also with a left context and substitution σ,

    P, p:P, k_h:H(P) for every closed h:H(U)       σ = [P:=U,p:=u,k_h:=h].

The left side is countable. Every term uses finitely many declarations.
Extend the pair in **all** the following ways, iteratively.

* Add a fresh type variable on both sides.
* For any left type A add a fresh y:A on the left and y:Aσ on the right.

Extend σ by identity on the new name. Keep the left labels in the tree,
including when right contexts coincide. At a right type T admit exactly
the candidates C_A for left types with Aσ=T up to renaming. At each
descendant C_A contains the βη classes of σ-images of terms of type
A in **that node's left context**. Weakening gives persistence and
restricting C_A gives the same construction at the new node. Every
right type itself works as a left type. Every other preimage replaces
some occurrences of the closed U by P. The occurrences are disjoint
by finiteness, giving the claimed bound.

For any source type F, assigning its variables the pairs (Aᵢσ,C_Aᵢ)
gives **exactly** C_{F[Aᵢ]} at every node. Prove this simultaneously
for all assignments and worlds by induction on F.

* Variables use the assignment. At arrows, apply a left preimage to
  any argument preimage in any future node. Conversely extend by a
  fresh y at the left domain and its image. The applied right term
  has a left preimage in that extension by the result induction.
  Abstract y there. Term η gives a preimage at the original node.
* At ∀, instantiate the left preimage by the left type indexing
  the chosen candidate. Type substitution commutes with σ by
  freshness, so the body induction applies. Conversely extend by
  a fresh Z and test at Z with C_Z. Abstract Z from the resulting
  left preimage. All earlier declarations avoid Z. Type η gives
  the required preimage at the original node.

This proves menu closure as well. At U take R=C_P. The preimages p
and k_h give u in R and **all** closed h in H(R). But u cannot be
in C_U at the root. A left term witnessing this would use only
finitely many k_h. Abstract P, those operations and p to obtain
(1), including the impossible zero-operation case. This proves the
equivalence without assuming that H(U) is inhabited.

## Checks and remaining step

Run `python3.12 -B experiments/global-feedback/callbacks.py`.
The [probe](../experiments/global-feedback/callbacks.py) tests depths
1 to 4, selection at 1, 2, 3 and 5 slots, both η controls, the two
operations at E and their reversal. Three tests at U=∃P.H(P) leave
(1) as an explicit premise and compare the composite before and
after using it. They supply no solution. Lean 4.33.1 via
`lake env lean --stdin` in `formal/` checked the closed typings at C
and all four open tag and predecessor equations with F17.Has and
F17.Conv. The first transcription used a wrong type index in M, caught
by typing. The corrected equations report only propext. The translation
and model argument are informal.

**Open.** Construct the simultaneous obstruction for arbitrary H
without using absence of a reader to prove u outside C_U, or find
one H where all such attempts must fail. The paired model identifies
the precise remaining condition. It does not establish it.
