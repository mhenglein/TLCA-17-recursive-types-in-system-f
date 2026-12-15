# A single model for all open contexts

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7734139061) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a02aa9ff74cb1518adb248190344280510a0be44)

**Informal result.** For the [working Mendler question](../research/problem.md),
even an open split G(S) ≤ S with arbitrary extra assumptions would
give a closed solution, possibly at a different type. The same holds
for a cycle of the following steps. Consequently the
[simultaneous test](global-callbacks.md) can use **one ordinary model**
for all types, all private representations and all auxiliary contexts.
Its construction below still needs absence of cycles.

## The test

Take all finite System F types over a common supply of type variables.
Programs may use any finite auxiliary context. Work up to open βη,
with a fresh independent input in each equation. Bound names are
fresh, and types are identified up to renaming bound names. Write O = ∀X.X,
I = ∀X.X→X and G(S) = ∃X.X→S. Use two kinds of directed edges.

* S ≤ T means maps S→T and T→S with composite identity on S.
* S ↝ U for U = ∃P.H(P) = ∀A.(∀P.H(P)→A)→A means there are a
  finite type Q and terms in the auxiliary context satisfying

      hᵢ : H(Q)          iⱼ : S→Q           1 ≤ i ≤ n, 1 ≤ j ≤ m
      r  : ∀P.H(P)→…→H(P)→P→…→P→S
      r[Q] h₁ … hₙ (i₁ x) … (iₘ x) = x                        (1)

  for n,m ≥ 1, with n operations and m inputs. P is fresh for S, Q and the
  context. Only the inputs iⱼ x receive x. No law on the rest of Q
  is required. Without inputs the left side has no x, impossible
  by normal forms.

**YES iff some finite cycle uses ↝ at least once.** In particular,
to get YES from G(S) ≤ S it is harmless for both maps to use a free
b:O. Also S, Q and U in (1) can all be different. In the reverse
direction a full solution gives G(S) ≤ S at some closed S by the
[one-map argument](global-one-map.md#necessity). Always S ↝ G(S)
by taking Q=S, both maps identity and r[P] f p=f p.

## A failed way to rule out cycles

No natural number assignment can be nondecreasing on ≤ and strictly
increase on ↝. Put S₀=O and Sₙ₊₁=G(Sₙ). Besides Sₙ ↝ Sₙ₊₁ we have
Sₙ ↝ U for **one fixed** U and all n. Take H(P) to be the Church pair
of P→O and P→G(P).

Use b:O. Send x:O to a package at I with map λ_.x. Decode a package
at X,j by j (b[X]). This gives c₀:S₀→S₁ and d₀ back with d₀ c₀=id.
Here and below G(f) postcomposes a package's map with f, forwarding
its answer type and hidden type unchanged. Both identity and composition
hold on free packages by η. Put cₖ₊₁=G(cₖ), dₖ₊₁=G(dₖ).

At Q=Sₙ give the pair (d₀ ∘ … ∘ dₙ₋₁, cₙ), with empty composite
identity. For abstract fields a:P→O and g:P→G(P) start with r₀=a
and put rₖ₊₁=G(rₖ) ∘ g. At these actual fields rₖ=dₖ ∘ … ∘ dₙ₋₁
for k≤n. In the step k<n, cancel dₙ₋₁ cₙ₋₁ under G. Thus rₙ=id.
Use a single input i₁=id. This gives an infinite increasing chain
with a common upper bound. It supplies no return edge.

## Compile a cycle

Contract any S ≤ T ↝ U to S ↝ U **before** translating. Precompose
the input maps with S→T and postcompose the reader with T→S.
Rename unrelated term assumptions apart. In the resulting finite
cycle substitute O simultaneously for all free type variables, then
b[D] for each auxiliary variable of resulting type D, with fresh b:O.
So each edge uses only b, and its types are closed. There is no
closed source value of O.

We prove for every remaining edge S ↝ U a **closed** split

    G(S*) ≤ U*.                                                  (2)

Use the same closed [index C, point c₀ and selectors](global-callbacks.md#an-index-type-c)
throughout. Here c₀ denotes the index point, unrelated to the example.
At any K, join packs finitely many functions C→K into one C→K
and selᵢ recovers the ith function by open βη. Write L(D):G(D)
for the package at O with map λo:O.o[D].

    X*=X       (A→D)*=(C→A*)→D*       (∀X.A)*=∀X.X→G(C→X)→A*.

Insert C and G raw. For each type variable use a point p_X:X and
marker m_X:G(C→X). Supply the following pair at a type operand A.

    δ_X = p_X                    M_X = m_X
    δ_{B→D} = λ_:C→B*.δ_D        M_A = L(C→A*) for compound A
    δ_{∀X.D} = ΛX.λp_X m_X.δ_D.

In particular δ_O = ΛX.λp_X m_X.p_X has type O*. Translate x:A as
a variable of type C→A*. At current c:C the term clauses are

    xᶜ = x c                       (s t)ᶜ = sᶜ (λd:C.tᵈ)
    (λx:A.t)ᶜ = λx:C→A*.tᶜ         (s[A])ᶜ = sᶜ[A*] δ_A M_A
    (ΛX.t)ᶜ = ΛX.λp_X m_X.tᶜ.

Type translation commutes with substitution by structural induction.
Substituting A*,δ_A,M_A for X,p_X,m_X in **both** witnesses for B
gives those for B[A/X]. At X this is the substitution itself. Other
variables are unchanged. A compound stays compound, so L specializes
literally and the point follows by induction at the result or under
the fresh binder. This proves type β by induction on terms. Ordinary
substitution uses λd.tᵈ for the variable at every index, giving term β.
Typing follows from the same clauses. The two η expansions translate
to λx.sᶜ (λd.x d) and ΛX.λp_X m_X.sᶜ[X] p_X m_X. Both contract.
Now replace the translated b by λ_:C.δ_O.

Set `V=S*`, `W=Q*`, `K(P)=C→H*(P)`, translating H **before** substituting
the private type. Put

    k₀ = joinᵢ (λc.hᵢᶜ)                                    : K(W)
    J v = joinⱼ (λc.iⱼᶜ (λ_.v))                            : C→W
    R[P] p k z = r^{c₀}[P] p L(C→P) (selᵢ k)ᵢ (selⱼ z)ⱼ        : V

for p:P, k:K(P), z:C→P. Translate (1) at c₀ with x replaced after
translation by λ_.v. The operand Q is closed and hence compound.
Selection at every index now gives R[W] δ_Q k₀ (J v)=v. We need
this equation only at δ_Q. The marker carries an entire function
of the index because fixing an input at c₀ can lose later calls.

    U* = ∀A.A→G(C→A)→(C→∀P.P→G(C→P)→K(P)→A)→A
    E w[A] a m k = (k c₀)[W] δ_Q (G(J) w) k₀
    D t = t[G(V)] L(V) L(C→G(V))
              (λ_:C.ΛP.λp m k.G(R[P] p k) m).

The decoder can choose G(V) as answer with point L(V). No point
of a fresh answer type is assumed. These closed maps give D(E w)
equal to G(R[W] δ_Q k₀ ∘ J) w = w, proving (2).

Compose around the cycle. If G(A) ≤ B and G(B) ≤ D, lift the first
split through G and compose to get G(G(A)) ≤ D. Thus Gⁿ(A) ≤ A
for a closed A and n≥1. For n>1, in context b:O we can insert
extra layers by T ≤ G(T) for any T. Package t at I with constant
map t and open a package at X,j by j (b[X]). The context matters.
For T=O a closed decoder would inhabit O since G(O) has L(O).

We now have e:G(A)→A and d back in context b:O. Contract
G(A) ≤ A ↝ G(A) to one edge G(A) ↝ G(A). Explicitly take H(P)=P→A,
Q=G(A), h=e, i=id and r[P] g p=d(g p). Apply (2) once to this
edge. The resulting closed split at `(G(A))*` yields the
[full construction](global-one-map.md#sufficiency).

## One model, with no changes of world

Here is an equivalent **NO** test. All contexts below mean supplies
of declarations with each judgment using finite support. Let Δ have
countably many base type variables and infinitely many ordinary
variables of each type over them, including b:O. Outside Δ reserve
one distinct u_T:T for **each** type expression T over base variables.
Also reserve infinitely many other type variables and infinitely many
further term names at every raw type over all the type variables.

At each raw type use the terms there modulo βη. Admit a nonempty
menu of subsets. Variables receive a raw type and an admitted subset.
An arrow tests all passing inputs. A universal tests all raw types
with every admitted choice. Require closure of menus under all these
interpretations. Assign each base type variable to itself with a
distinguished admitted subset, giving the ordinary interpretation ⟦T⟧. Require all Δ
variables to pass there. As usual type substitution commutes with
interpretation by induction, so all typed terms pass under passing
substitutions by induction on typing.

The challenge is **one** such model satisfying both conditions.

1. Every u_T is outside ⟦T⟧.
2. For every H,Q over the base variables, with P the extra slot of H
   and U=∃P.H(P), there is one admitted R at Q. It contains every
   term at Q over Δ and u_U. Every h:H(Q) over Δ belongs to H(R),
   interpreting the base variables as above.

One can even include in R all terms using Δ and any u_T for which
U reaches T in the graph, allowing the empty path.

The two basic conditions exclude a solution. For a split G(S) ≤ S
take H(P)=P→S and Q=G(S). Then u_{G(S)} is in R. The encoder
passes R→⟦S⟧ and the decoder takes its result into ⟦G(S)⟧,
contradicting the free equation.

### Why a single model suffices if there is no cycle using ↝

Give each pair H,Q its own fresh left variable Pᵢ sent to Q by σ.
Keep all ordinary and reserve type variables unchanged. Use these
left declarations, with no left u_T.

* Keep Δ identically. For each pair add kᵢₕ:H(Pᵢ) sent to every such
  h in turn, and pᵢₜ:Pᵢ sent to each t allowed in R by the stronger
  requirement. Use one fresh declaration per term.
* For every left type A pair infinitely many reserve variables y:A
  with y:Aσ on the right. Partition the right reserve at each type
  among its countably many preimage types. There is always at least
  one, the right type itself.

At raw D admit exactly the sets C_A of classes of σ-images of left
terms at A, for all Aσ=D. Interpret base variables B by C_B.
The interpretation of F under choices (Aᵢσ,C_{Aᵢ}) equals C_{F[Aᵢ]}
by induction on F. Forward closure uses left application and left
type application at the type indexing the chosen set. At an
arrow, for the reverse take a fresh paired y at the left domain.
Applying to y gives a preimage by induction.
Abstract y and use η. Right images of k and p use no reserve names.

At ∀ test at a reserve Z fresh for the term, its finite context and
all types in the assignment used by F, with C_Z. The preimage may
use extra left term declarations whose types mention Z. These can
only be reserve variables. Replace each by b[A] at its own left
type A. Their right names were fresh for the original term and
the required instance, so the image equation is unchanged by this
substitution. Now abstract Z and use type η. This proves menu
closure in the same single universe. Finite support is essential
for freshness. The witnesses k and p give condition 2 with R=C_{Pᵢ}.

Suppose a left term at T has image u_T. Eliminate its reserve term
variables by b[A] and reserve type variables by O. The equation
persists. At least one p image must supply u_T. Give u_T a separate
fresh name per pair in the finitely many p images. Normalizing and
then identifying those names gives u_T. Identification preserves
β-normal η-short forms since only free names are merged. So before
identification the result was one of these names. Keep its pair
H,Q. Thus U reaches T. In all other pairs replace the separate
name **inside** each input by b[T]. Keep the entire selected block.

Specialize all other pairs on the left to their actual types and
the indicated images, with those defaults. Only the chosen Pᵢ
and its finitely many k and p declarations still need abstraction.
The k images are independent of u_T. Each remaining p image gives
an input function by abstracting the surviving name u_T. All other u
names are ordinary auxiliary assumptions for this equation. Abstract
Pᵢ and those declarations to obtain (1) at S=T, padding an unused operation by
b[H(Q)] if needed. Hence T ↝ U, closing a forbidden cycle.

Replacing whole inputs can fail. In k ((l q)[P] p) take k:P→O,
p:P, l:Z→I, q:Z. Set P=I→O, k g=g (b[I]), p=λ_.x and Z=I,
l=id, q=ΛB.λz:B.(λ_:O.z) y with x,y:O. The result is x.
Replacing y by b[O] still gives x. Replacing q by b[I] leaves a
neutral head b. This tests the extraction only. The surviving pair
gives O ↝ G(O), without a return path supplied here.

## Checks and gap

Run `python3.12 -B experiments/global-feedback/families.py`.
The [probe](../experiments/global-feedback/families.py) tests 920
substitutions, an incorrect η marker, swapped inputs, a wrong branch
and a frozen index. It checks both substitutions in the two-pair
example, then (1) and (2) on free variables at n=0 through 4
in the bounded chain. Three further composites at S=U
leave (1) as an explicit premise. The type checker caught an initial
double translation of the actual private type, corrected above.
Lean 4.33.1 via `lake env lean --stdin` in `formal/` proved typing
of δ for all well-scoped types with a point for each free variable,
assuming C is well-scoped at every depth. The closed corollary uses
only propext and Quot.sound. Conversion and the model are informal.

**Open.** Construct the model without assuming absence of cycles, or
find a cycle using ↝. No carrier in the chain test was shown to
return to its starting type.
