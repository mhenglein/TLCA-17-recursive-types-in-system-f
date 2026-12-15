# A hidden type name versus a hidden point

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7728821255) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/54e98c5325a66622b96a2559530fb91ebfda6075)

Write U ≤ T for closed maps with identity composite on a **free**
u:U under [open System F βη](../research/problem.md). Use

    O = ∀A.A                 I = ∀A.A→A
    L = ∀A.(∀X.A)→A          E = ∀A.(∀X.X→A)→A
    G(U) = ∀A.(∀X.(X→U)→A)→A.

L carries a type name. E also carries a point of that type.

**Informal results.** A single closed carrier accepts G(U) for all
finite expressions U built with O, L, G and arrows in any order.
There is even a fixed pair of programs at another carrier passing
every iterated package test with final variable at L. Yet **neither
carrier admits G(E)**, and both admit E. Thus no pair at either
carrier can split G of that carrier. The [direct test](#direct-test-of-the-one-map-equation)
applies to the one-map equation at arbitrary closed carriers.

## Try to force the contradiction by nesting names

[One hidden name](global-private.md) defeated the carrier for all
Boolean arrow trees. But even every finite nesting Gⁿ(L) can fit in
one carrier by [C028](../research/claims/C028.md). G acts on a map f
by forwarding the index and postcomposing the field with f. This
preserves identity and composition on open terms by both η rules.
Use the maps between L and G(L) displayed below as the base edges.

Try all mixtures of positive and negative arguments at once. A single
private tuple with a slot per subtree fails already at O→L. A closed
inhabitant would have to supply an O. We fix this by separating sorts.

### A finite grammar

Take finitely many sorts and named rules, each a finite System F type
template F with input sorts s₁,…,sₖ and result sort r. A template
has only its k type parameters free. It can use each any number of
times under either sign and under quantifiers. Insert the children
without capture. Nullary rules are allowed. Suppose every sort has
a representative and any two expressions of the same sort admit
closed maps both ways, with **no equations required**.

For each sort s there is one closed Rₛ with U ≤ Rₛ for every expression
U of that sort. Use a Church existential package with private types
K and Cᵢ for all sorts i. It holds

    start : K                    next : K→K
    into_F : K→F(Cₛ₁,…,Cₛₖ)→Cᵣ       for each rule
    out_F  : K→Cᵣ→F(Cₛ₁,…,Cₛₖ)       for each rule
    root : Cₛ.

Thus Rₛ = ∀A.(∀K C₁…Cₘ. K→(K→K)→…→Cₛ→A)→A.
To encode U collect its finite tree, also including a default instance
of every rule on the representatives, the representatives themselves
and all their subtrees. Cᵢ is the Church tuple of the collected
nodes of sort i. At a node v of
type V get a split pᵥ:V→Cᵢ, qᵥ:Cᵢ→V by inserting the input at v,
using the given maps **from that input** for the other slots, and
projecting at v. Only slots of the same sort occur within Cᵢ.

Number the instances of each rule from zero. Use K the Church type
of selectors on d positions, with d the maximum row length. Start at
zero and advance cyclically by rotating the arguments. Each method
chooses from its finite row, padding short rows with their first entry.

At v=F(v₁,…,vₖ), lift the child pairs p,q to a pair +,− between V
and F(Cₛ₁,…,Cₛₖ). Use the [two-sign transport](global-cancellation.md#a-smaller-carrier-when-the-fields-depend-on-a),
reversing at arrow inputs and fixing locally bound variables. It gives
− ∘ + = id. Supply the following methods at v's index.

    into_F = pᵥ ∘ −              out_F = + ∘ qᵥ.

Store p_root u as the root. To decode, rebuild pairs Pᵥ,Qᵥ inside
the package handler at the abstract types. Use the same index via
start and next. With +′,−′ built from the child P,Q use

    Pᵥ = into_F ∘ +′             Qᵥ = −′ ∘ out_F.

Return Q_root applied to the stored root. After opening the encoding,
induction gives Pᵥ=pᵥ, Qᵥ=qᵥ by the one composite − ∘ +. No tuple
η equation is assumed. The terms depend on U. Rₛ does not.

For O,L, arrows and G, use two sorts. At sort 0 give a map to O,
at sort 1 give a closed inhabitant. O has sort 0, L and G have sort 1
(use hidden O and abort for G). Only 1→0 has sort 0 among arrows,
by application to the chosen input. Otherwise use a constant function
or eliminate O. Each sort now has the required maps. In particular
R₁ accepts all G(U), even for U of sort 0.

There is a strict limit to bootstrapping. If R₁ ≤ V for a generated
V then V is inhabited, hence of sort 1. Now V→V ≤ R₁ ≤ V. For such
a split p,q and a fresh f:V→V put δ = λx:V.f (q x x).
The term t=δ (p δ) satisfies t=βη f t. A finite normal form cannot
equal itself under a fresh head f. Thus **no generated V can even
contain R₁ as a retract**.

## Even a fixed pair passes every depth at L

Use the [weak coalgebra calculation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/f2bf3b7d17a46910cf2ecd7af360d967bdff9f95/notes/global-recurrence.md)
of 17-ARBITRARY with G in place of the continuation functor. Here
one more projection preserves even the last open variable at L.

    N = ∀A.(∀C.C→(C→G(C))→A)→A
    pack_C(x,f)[A] h = h[C] x f
    d n = n[G(N)] (ΛC.λx f.G(λy.pack_C(y,f)) (f x))
    e w = pack_{G(N)}(w,G(d))               j = e ∘ d.

Thus d ∘ e = G(j), d ∘ j = G(j) ∘ d. Forget the field by

    forget_U w[A] k = w[A] (ΛZ.λg.k[Z])        : L
    φ l[A] h = l[A] (ΛZ.h[Z] (λz.l))         : G(L)
    i l = pack_L(l,φ)                          r = forget_N ∘ d.

Forgetting after any G(f) is forgetting. Therefore r ∘ i = id and
r ∘ j = r. Take E₀=i, D₀=r and iterate the **same** e and d.

    Eₙ₊₁ = e ∘ G(Eₙ)              Dₙ₊₁ = G(Dₙ) ∘ d
    Dₙ ∘ jᵐ ∘ Eₙ = id              on Gⁿ(L), all n,m ≥ 0.

The step reduces to G of the preceding equality at m+1. But
d(e w)=G(j) w differs from w for free w:G(N). On expanding the
handler, j(g z) begins by packing a state and g z is neutral. The
base projection r was essential. We next rule out **all** replacement
programs at N and R₁.

**Exploratory Lean check.** After [2df31f1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2df31f19e9876cc80de57271b3f6fe99177a784b),
`lake env lean --stdin` in `formal/` (Lean 4.33.1) checked the
induction for every n,m on ordinary types and functions, assuming
identity and composition of map, de = G(j), dj = G(j)d, ri = id
and rj = r. `#print axioms Test.exactAt` reported only `Quot.sound`
(function extensionality). This checks the abstract calculation.
It does not formalize System F conversion or the obstruction below.

## A missing value at an admitted type

Test G(E) ≤ T. Use [syntactic candidates](global-private.md#omit-one-literal-type)
in the fixed context Δ of distinct type variables b,a,R,Y with

    y:b      x:a      u:∀H.H→R      s:∀Z.(Z→E)→Y.

Admit **all** types over Δ. A candidate is any subset of Δ-terms
at the type modulo βη, except that literal b admits only the empty
set and literal a only the full set. Arrows test by application,
universals by every admitted assignment. The substitution lemma for
a separate source context still holds. Variable operands keep the
assigned set, compounds stay compound and so admit their interpreted
set. All term clauses follow by typing induction. In particular a
variable can be assigned the full set at a compound without claiming
that the compound's own interpretation is full.

Choose the following subsets of βη classes at R and Y.

    u[J] t    for all J ≠ b and every t:J
    s[J] f    for all J ≠ a and every f:J→E
    s[a] f    when f sends every Δ-term at a into the interpretation of E.

These definitions are nonrecursive. The closed interpretation of E
uses the fixed menus, independently of the assignment to Y. The
empty set at b makes u pass. At a, s tests only the full set, so s
passes too. But v = ΛA.λh.h[b] y fails E at R,u, since u[b] y is
excluded. For j = λx:a.v the term s[a] j
fails at Y, since the only choice at a contains x and j x fails E.
Allowing empty at a or full at b destroys this test.

### Which arguments pass automatically?

Call a type full at an assignment if every Δ-term of the resulting
type passes. Use the following sufficient grammar.

* A variable assigned full, any closed prenex type, or L.
* An arrow with full result, regardless of domain.
* G(V) with V full.

For a closed prenex type all quantifiers come first followed by
simple arrows and variables. In an expanded normal form its fresh
result atoms cannot be headed by any variable of Δ. The new arguments
are simple, so this persists recursively. The term has a closed
representative and passes by typing. At L the expanded form must
call its supplied handler at some type, and every type is admitted.
At G(V) expand to ΛW.λk.k[J] g. Only k can end in the fresh W.
After supplying an actual answer and handler, J becomes an admitted
type. Pick any allowed set there. The field g passes because its
result V is full. The same proof works if V has assigned parameters.
The arrow clause follows directly.

### A necessary condition for an arbitrary closed T

Follow ∀ bodies and arrow results in T to its terminal variable B.
Keep these initial type and term binders, in order. Similarly follow
the type K of one initial term argument k to its terminal variable.
Call the type binders on **this second path** private. At each arrow
on this path keep the domain as a field.

If G(E) ≤ T then some K passes the following test.

1. Its terminal variable is B or a private variable Z.
2. Some field lies **outside** the sufficient grammar above, counting
   only private variables other than the terminal variable as full.
   The initial type variables are not counted as full.

In particular this condition is necessary for G(T) ≤ T whenever
E ≤ T, by lifting. It also applies to any solution of the one fixed
positive body G(E) + G(X), using Church sum. G(E) retracts into this
sum by the left injection and a constant default on the right (take
the package at O). The [recursor-to-split argument](global-one-map.md#necessity)
uses the covariant action of the sum and G on maps, which preserves
identity by η.

**Proof.** Use the [single head call](global-routing.md#the-general-statement)
on constructed packages. For fresh X,j:X→E one obtains

    (c[X] j)·σ = s[X] j

with c closed and σ typed using only Y,s. Break σ at the end of
the initial path of T into σ₀ and a suffix ρ. First apply c[X] j to
the **fresh** binders of that path and normalize at B. A j head is
impossible. An argument of type X would yield a closed O by setting
X=O, j to abort, substituting σ₀ for the binders and taking Y=I,
s constantly identity. So the head must be an initial k. Its type K
must end in B or a private Z. A different initial atom could not be
eliminated to B. With no initial k the required head is absent.

Now substitute σ₀, X=a and j constantly v. By the typing lemma all
of σ passes in order at the Y,s interpretation, with each initial
type assigned the interpretation of the operand from σ₀. In particular
the actual k passes K. Follow the normal call of k through its private
binders, keeping the **actual** type operands. Assign each nonterminal
private variable the full set. This is allowed even when the operand
is a, since the type operands before specialization used only X and
initial type variables and now use at most a,Y. None is literal b.

If K ends in B, passing all fields now gives a passing result at B.
If it ends in a private Z, there can be a further stack τ in the
normal call from the chosen operand J of Z down to B. Before
specialization J must be B or compound, since no other atom could
reach B. After specialization it uses only Y or is compound. In
particular it is neither a nor b. Assign to Z the allowed set

    { z at the actual type J | z·τ passes at the assigned B }.

Here τ is already specialized. It is a fixed typed stack and can
itself mention v. This definition requires no passing claim on τ
and uses only the earlier interpretation of B.

If every field were in the sufficient grammar, **every** supplied
field would pass, including ones mentioning v. Applying k in order
therefore gives a passing result at B in either case. The passing
suffix ρ gives a passing answer at Y, contradicting s[a] j. This
proves the test. No limit on the type arguments of either program
or on duplicated calls was used.

### Direct test of the one-map equation

For any U, the proof just needs a failing Δ-term v:U and a passing
s:∀Z.(Z→U)→Y with s[a] (λx.v) failing. Use the same head argument
with U=T for the [one-map equation](global-one-map.md) itself.
The necessary condition is unchanged except that the sufficient
grammar for fullness now uses only full variables, arrows with full
result and closed prenex types. Drop L and G from it.

Omit literal b altogether, keep a full only and use this new context
over b,a,R,Y. The observer ℓ takes a type argument alone.

    x:a        ℓ:∀H.R        s:∀Z.(Z→T)→Y
    h = ΛZ.λg:Z→T.ℓ[Z]       h : ∀Z.(Z→T)→R.

The prenex argument is unchanged. Take the subset at R of classes
ℓ[J] with J≠b. Both ℓ and h pass. A solution c,d supplies a closed
t₀ = c[O] (λo.o[T]). Set v = c[b] (λ_.t₀). If v passed T, the
closed decoder applied to v at R,h would give a passing answer. Yet

    d v[R] h = h[b] (λ_.t₀) = ℓ[b].

Thus v fails. As before take the subset at Y of all classes s[J] f
for allowed J≠a, plus s[a] f when f sends every Δ-term at a into the
interpretation of T. Then s passes but s[a] (λx.v) fails. No typing
lemma is applied with b as an allowed substitution. No full split
on free packages is assumed in this version.

## Consequences and boundary

N has just one K, with fields C and C→G(C) and terminal B. Both
fields are full. In R₁ the private index and state types are full.
All method and state fields are then full too, by the grammar for
O,L,G and arrows. Thus G(E) fails at both carriers.

E retracts into N. Forward the caller's hidden type and point, adding
the constant step returning a package at O. Drop the step on the way
back. For R₁ use the hidden type and point as K and start, identity
as next, representatives O,L for the states, and the closed tag of
I at L as root. Each method at these representatives exists in both
directions by its sort. Drop all but K and start on decoding. Both
composites return a **free** E by η. Hence neither carrier admits its
own G split, despite all finite tests above.

The condition can survive. For example G(E) has a field Z→E,
outside the grammar, and admits G(E) by identity. A private terminal
can also force a nonfull field just to return that terminal. The
condition does not decide all finite carriers. A global argument
needs to distinguish the actual use of such fields from the mere
availability of a nonfull type.

## Controls

Run `python3.12 -B experiments/global-feedback/signature.py`.
The [probe](../experiments/global-feedback/signature.py) checks the
two-sort grammar through four nodes (4 refutable and 20 inhabited
types), Gⁿ(L) through n=8, and four failures with the wrong table
index. It checks the fixed pair through n=6, failure at G(N), and
both E splits on free variables and the literal point. It typechecks
the direct test at an abstract T and normalizes the right side of
the assumed law, keeping c,d opaque.

The private terminal exception matters. For V=G(E) take

    T = ∀A.(∀Z.((V→A)→Z)→Z)→A
    e v[A] k = k[I→A] (λh.λ_.h v) i
    d t = t[V] (ΛZ.λl.l id_V).

Here i is the polymorphic identity of type I. Giving Z the full set
would incorrectly exclude this working split. A further 707 split controls
add a field D→D to the package for every closed D through eight nodes.

Among all 10,180 closed types through ten nodes (variable, arrow
and ∀ each cost one), the direct test excludes 7,845 for the one-map
law. The point test excludes 7,846 for G(E), leaving respectively
2,335 and 2,334 undecided. Passing either necessary test leaves
existence unresolved. The general proofs are informal.
