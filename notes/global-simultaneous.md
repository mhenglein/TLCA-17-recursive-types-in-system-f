# One semantic recursor passes both tests for G

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721975990) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8f27fe0dba39f290ed35ecf17aba74c3b794e3f9)

**Informal result.** The [two tests](global-coherence.md#exact-test-at-g)
and the mixed variants below admit the **same** semantic constructor,
left inverse and recursor at a single finite System F type. They satisfy
the [full open law](../sources/mendler.md#what-is-computed) in the model.
These tests alone therefore cannot exclude all representations at G.
The construction uses an external fixed point. It gives no System F
terms witnessing the law or βη conversion proof.

    G(A) = ∀Y.(∀Z.(Z→A)→Y)→Y       J(A) = ∀Y.(A→Y)→Y
    V = ∀X.(X→X)→X                  T = J(G(V))
    K(Y) = ∀X.(X→T)→(X→Y)→G(X)→Y

## Try to break recursion first

A raw split L C = id suggests solving R[Y] k t = k[T] id (R[Y] k) (L t)
by a fixed point. This fails pointed totality at **any** carrier. On
the complete natural-number web use the candidate of all finite initial
segments, including ⊥ = ∅. The stable successor s(x) = {0} ∪ {i+1 | i ∈ x}
preserves it. The semantic step k[X] i r q = s(r ⊥) passes since ⊥
is always related. But R[Y] k ⊥ would be a finite initial segment fixed
by s. Even the open equation alone on C(⊥) yields this contradiction
if C(⊥) = ⊥. We will give all constructor outputs a common token.

Use the [coherence webs and arrow test](global-coherence.md#can-a-finite-type-bound-the-web).
For any positive finite arity choose an upward closed family D of sets
of coordinates. At each variable allow **all** relations containing
F_D, the tuples empty on some I ∈ D, arbitrary elsewhere. Use this
choice throughout, including under ∀. Arrows and ∀ contain F_D by
induction, so the usual typing induction applies. Empty D is unrestricted.
Taking just the full coordinate set as the sole member is pointed.

Write F A for the finite subsets of a complete web A, and E(x) for
all finite subsets of x. For complete A both G(A) and J(A) have complete
web F A. Their continuation tokens are single demands, since distinct
A-cliques are compatible. Evaluation at a value x is E(x).
Apply maps to tuples and relations componentwise. For any allowed Q at A,

    D nonempty    J(Q) = G(Q) = F_D ∪ E(Q)
    D empty       J(Q) = E(Q)       G(Q) = E(all tuples).

Indeed use the [same observer](global-coherence.md#exact-test-at-g),
with trace (p,p) into F A. It reads each continuation clique unchanged.
Choose the displayed right side as answer relation. At G the observer
uses j ⊥, related for nonempty D. At J it uses the argument directly.
Thus observed tuples must lie in the indicated set. Conversely test any
related handlers on the witness tuple, using constant j at G. When D
is empty choose an empty hidden relation for arbitrary constants.
Forced tuples pass by induction.

## A single observer for V

Its web W is complete. Tokens are finite rooted directed acyclic graphs
up to isomorphism, with every vertex reachable from the root by following
child edges. Sharing matters. Here is the two-copy argument.

On a finite minimal supporting web X a token (P,y) demands an arrow
clique P of clauses (p,x) and outputs y. Let B be the union of the
iterates of P from ∅. These form an increasing sequence of cliques
stabilizing at B.

* If y is outside B, use disjoint copies of X with cross edges exactly
  when at least one endpoint is in its copy of B. Two clauses producing
  outside vertices each need an outside child. Their inputs conflict.
  All other cross outputs are distinct and coherent. So the demands
  fit together but the outputs y conflict.
* Identify B in the copies with no cross edges between the remaining
  vertices. Two clauses needing outside children have conflicting inputs.
  A clause with all children in B is shared, since its output is in B.
  It fits any clause of either copy by the original clique condition.
  Equal outputs y force equal demands, so no vertex outside B occurs
  by minimal support.
* Now X = B is complete. Each vertex has exactly one clause. Its
  children appeared strictly earlier in the iteration. Identify the
  subgraph below y, including y itself, in two copies with all remaining
  cross edges. Their union is functional in the output vertex, hence
  compatible. Equal demands again force this subgraph to be all of X.

Conversely use one clause per vertex of such a graph on complete X.
For any two graphs embedded into a common web, if their clauses fit,
iteration of the union from ∅ reaches every vertex by height induction.
Thus the combined support is a clique. Equal roots force equal child
sets by arrow coherence, then equal clauses recursively throughout.
This proves both validity and pairwise coherence.

Define S(v)[X] f = f(v[X] f). It acts on W-cliques by

    S(v) = {d | β(d) ⊆ v},     β(d) = set of rooted child subgraph shapes of d.

To see this, take a complete web A with disjoint copies of every finite
rooted graph above. Attach an infinite chain of new unary parents above
each vertex. Use the endomap f with one clause per vertex requiring its
children. For **any** v, the observation v[A] f contains a vertex exactly
when its downward graph belongs to v. Indeed the unique clause for
each output forces precisely that graph, including shared vertices.
In particular at each chosen root d we read the bit d ∈ v directly.
Applying f once reads the conjunction of its child bits, proving the
formula for S.

For D nonempty the exact relation at V is

    V_D = ⋃ₙ Sⁿ(F_D),    n ≥ 0.

For necessity use A,f in every coordinate. At X use the entire union

    P = ⋃_{m ≥ 0} { (fᵐ(bᵢ))ᵢ | b ∈ F_D at A }.

The exponent may vary between tuples. Stage zero includes F_D. Applying
f in each coordinate moves stage m to stage m+1, so the tuple of f's
preserves P. A single stage would fail this test in general.

For related v the observation (vᵢ[A] f)ᵢ belongs to P. **Now** choose
a witness n,b. The same n works for every coordinate and every vertex
because one observation reads all shapes. Let Uⁿ(d) add n unary parents
to shape d. At the nth unary parent of any vertex a of shape d,

    a ∈ bᵢ  iff  that parent belongs to fⁿ(bᵢ) = vᵢ[A] f
            iff  Uⁿ(d) ∈ vᵢ.

Hence bᵢ is the observation of wᵢ = {d | Uⁿ(d) ∈ vᵢ}. Every shape
occurs, so bᵢ = ⊥ implies wᵢ = ⊥ and w ∈ F_D. Thus Sⁿ(w) and v
have identical observations, proving v=Sⁿ(w).
Conversely S preserves relatedness by its defining term and forced
tuples pass. In particular the pointed test selects exactly simultaneous
finite iteration counts from ⊥.

## A split that handles unequal inputs

T has complete web Z = F(F W). Choose α : F W → W joining disjoint
representatives under a new root. Then βα = id. Use square brackets
for direct image and put

    ρ(d) = β[β(d)]        σ(z) = α(α[z])       ρσ = id
    h(x) = ρ⁻¹(x)         g(v) = σ⁻¹(v)        g h = id.

For B ⊆ F Z at G(T) and t ⊆ Z at T define

    Q(B) = {p ∈ F W | ρ[p] ∈ B}
    C(B) = E(Q(B))        L(t) = {b ∈ F Z | {σ[b]} ∈ t}.

Each output has a single finite requirement. The marker ∅ ∈ C(B)
requires nothing. Reading {σ[b]} tests exactly b ∈ B, so L C = id
by ρσ = id, even for b = ∅.

A failed shortcut kept the marker but tested just ρ[⋃z] ∈ B for
nonempty z ∈ Z. With D forcing the first of two coordinates, (⊥,B) passes at
G(T). The first output is nonempty, so both must be E-values at T.
If B contains {a},{b} but omits {a,b} for distinct labels a,b ∈ Z,
the second output contains {{σ(a)}} and {{σ(b)}} but omits their
union. The separate tests for each p ∈ z in C repair this.

The formulas give

    C(E x) = E E h(x)                 L(E E v) = E g(v)
    h(E a) = S(β⁻¹(a))               g(S v) = E(α⁻¹(v))
    h(E E v) = S²(v)                 g(S² v) = E E v.

For instance ρ(d) ⊆ a says every child shape maps into a by β.
At σ(z) the child shapes are exactly α[z]. In the first row,
ρ[p] ⊆ x iff p ⊆ h(x), and {σ[b]} ∈ E E v iff σ[b] ⊆ v iff b ⊆ g(v).
All inverse images here preserve ∅. They act by singleton demands
on complete webs, so even forgetting sharing in β causes no coherence
problem. For empty D, T admits E E of arbitrary tuples and G(T) admits
E of arbitrary tuples, so C,L pass. For nonempty D the layers of T are

    T₀ = F_D       T₁ = E(F_D)       Tₙ₊₂ = E E Sⁿ(F_D).

Their union is T's relation. C sends forced tuples into T₁ and
E(Tₙ) into Tₙ₊₂ by the formulas. L sends T₀ and T₁ into forced
tuples since L(∅) = L({∅}) = ∅. On Tₙ₊₂ the output is E g(Sⁿ w)
for w ∈ F_D. Here g(w) ∈ T₀, g(S w) = E(α⁻¹(w)) ∈ T₁ and for
n≥2 we have g(Sⁿ w) = E E Sⁿ⁻²(w) ∈ Tₙ. Only the forced coordinates
of w need be empty.

## The open equation

Take R : ∀Y.K(Y)→T→Y to be the least fixed point of

    H(r)[Y] k t = k[T] id (r[Y] k) (L t)    if ∅ ∈ t
                = ⊥                         otherwise.

The gate at ∀Y.T→Y→Y is a uniform stable map. Require the single
T-token ∅ and copy each Y-token by identity. Hence H is
interpretable with this gate and L as constants. As in the
[trace argument](global-coherence.md#recursive-computation-and-logical-relations),
iterate H from the empty polymorphic clique and take the union.
Finite demands give a fixed point. On **all** k,B at every Y the
marker and split yield R[Y] k (C B) = k[T] id (R[Y] k) B.

We prove relatedness directly for the fixed point R. For related
steps k, empty D allows instantiating k at T with the
empty relation. Both function arguments qualify vacuously and L t
qualifies at G for every related t. The marker is present there.
For nonempty D induct on the input layer. If t ∈ T₀ is empty on I ∈ D,
the gate gives R[Yᵢ] kᵢ tᵢ = ⊥ for i ∈ I. This suffices for F_D at Y
regardless of the other outputs. On T₁ use just F_D at T.
On Tₙ₊₂ use F_D together with the single tuple u ∈ Tₙ for which
L t = E(u). These are allowed choices for X in k. The identity
preserves the chosen relation into T, R[Y] k preserves it into Y
by the gate and induction, and L t belongs to G of that relation.
Every input above layer zero has the marker. This proves the claim
without requiring candidate closure under infinite unions.

## What the model forgets

For **every** A there is a term-closed map on G(A) that is the identity
on all cliques but loses a free type argument. Put O = ∀X.X and write

    erase B [Y] s = B[Y] (ΛZ.λj.s[O] (λo:O.j (o[Z]))).

Every handler reads just j ⊥ by the [empty-support argument](global-coherence.md#exact-test-at-g).
The web of O is empty, so o[Z] supplies ⊥. Thus replacing B by
erase B is invisible in this model, including to all the tests above.
For a free a:A, however, the distinct normal forms

    b_Z = ΛY.λs.s[Z] (λ_:Z.a)

at two different fresh Z both become b_O by β. No constructor precomposed
with erase can have the required open inverse.

In fact **C itself is denoted by a closed term** with the same loss.
For o:O, x:T, p:G(V), j:Z→V and f:X→X use

    hₒ x [X] f = x[X] (λp.f (p[X] (ΛZ.λj.f ((j (o[Z]))[X] f))))
    Q* B [Y] s = B[Y] (ΛZ.λj:Z→T.s[O] (λo:O.hₒ (j (o[Z]))))
    C* B [Y] r = r (Q* B).

Check hₒ on the single observer A,f for V. At a vertex of shape d,
v ↦ f(v[A] f) requires β(d) from v. Thus applying p to the inner
handler asks whether β(d) ∈ p. The outer f now asks p for all these
demands at the children, exactly ρ(d). Hence hₒ x observes d iff
ρ(d) ∈ x, so it denotes h. To read Q* use the observer into F W.
On input x the resulting handler returns E(h(x)), whose output p
requires exactly ρ[p] from x. So Q* gives Q and C* gives C. Yet on
b_Z at A=T, Q* always supplies λo:O.hₒ a. The typed constructor
collides on these inputs, ruling out an open syntactic decoder even
though its denotation splits. This is a limit of the model for G.

**Checks and limit.** [simultaneous.py](../experiments/global-feedback/simultaneous.py)
with `python3.12 -B` compares all two-copy tests with minimal iteration
through support size three (1/3, 2/60, 15/5484 labelled tokens pass).
It tests nested demands and 672 two-step observations on 21 graph
shapes, type-checks both closed operations, compares the two normal
forms before and after each, and checks the split on 65,536 inputs over
four labels. The shortcut fails 32,768 times on one pair of columns.
These are finite controls. The remaining question is
what condition on **syntactic** maps excludes semantic fixed points
like this one while surviving both η laws.
