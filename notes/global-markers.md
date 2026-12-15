# When can a type detect an intersection?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7736014357) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0a0336fa35126499de887e06d2a53b9906b32fea)

**Informal result.** Any carrier for the [one-map equation](global-one-map.md)
needs a negative ∀X with a use of X **a positive even number of
arrow domains below it**. This test applies even with arbitrary extra assumptions.
It is one half of an exact classification of the effect of adding an
intersection. The classification rules out a way to derive a
[negative cycle](global-order.md), and separates simultaneous recovery
of a label and a reader from the [working problem](../research/problem.md).

## Rule for retractions

Use explicit System F with open βη. Count arrow domains from the root,
giving even depths sign + and odd depths sign −. Give a type the set
of signs of all its ∀X at depth i with a bound use of X at depth i+2k
for k≥1. Other occurrences are unrestricted. A result use at i does
not count. Write S ≤ T for maps e:S→T, d:T→S with d(e x)=x for free x.
Term assumptions can all be replaced by instances of b:O, O=∀Z.Z.

**If S ≤ T then every sign of S is a sign of T.** In particular
G(S)=∀Y.(∀X.(X→S)→Y)→Y has sign − at X. Below we also handle the
weaker law on constructed packages, without assuming a split at T.
For example ∀X.X→X contributes neither sign. The X in (X→S)→Y
contributes via two domains inside the negative binder of G(S).

### Why absence of a sign gives inclusion

In a fixed raw context take terms modulo βη at each type. Reserve a set
of terms at each type, called the floor, containing all b-headed terms
and closed under further typed eliminations. At a raw type allow a
nonempty menu of sets containing its floor. Require all such sets at
compound types. As in the [name test](global-signature.md), assign each
type variable a raw type and an allowed set. An arrow tests every passing
input. A universal tests every raw type with every allowed choice,
applying the term at that type. Interpretations contain the floor by
induction. For instance a floor term at an arrow takes each passing
input into the next floor, hence into the required codomain. Substitution preserves interpretation. A literal variable
operand uses its assigned set, a compound stays compound. The typing
induction now gives passage under passing substitutions. Extra raw
variables used to build tests need not themselves pass.

Keep assignments fixed. Enlarge a single menu by adding the intersection
of two of its members. Call the old and new interpretations L and H.
If a type lacks − then H ⊆ L. If it lacks + then L ⊆ H.

First fix one policy. If X occurs positively in B only as the final
result atom, passage in B at both choices implies passage at their
intersection. Indeed each domain along the result spine has only
positive X, so an input passing at the intersection passes at both
choices by ordinary variance
(induct on types, reversing the direction in each domain). Carry both applications through all
domains, and take identical choices at the intervening universals.
At the result either both test the same set or the two tests give
membership in the intersection.

Now induct simultaneously for the two inclusions. Atoms are unchanged.
Arrows reverse the inclusion in the domain. At ∀ in the H ⊆ L direction
each old test remains available. In the L ⊆ H direction first transfer
all old tests by induction on the body. The current binder cannot have a
positive nonterminal use, so the preceding argument **at H** gives
the new test too. Inner menus remain at H in that last step.

### Why every counted occurrence gives a change

Here are explicit menus witnessing the converse. Follow result spines,
reading through ∀ and arrow results, with the domains as children.
A chosen use gives spines 0,…,h, one domain descent per step.
Its binder is on spine i and h−i is positive even. Give each universal
on this path its own fresh rigid raw atom, a for the chosen binder.
Assign free type parameters distinct further atoms.

On each spine j put a fresh neutral variable vⱼ of its initial type
with ancestor parameters specialized to the designated atoms.
Use **two** such variables at the last spine, vₕ₀ and vₕ₁. Take as
floor the b-headed terms and any call of one of these variables that
uses a wrong type operand along its spine, including all further
eliminations. These rules inspect β-normal η-short forms. A neutral
head and its supplied spine survive further eliminations, so this
floor is closed. No test has to recognize a tag inside System F.

At each designated atom admit the floor and the following full,
correctly tagged calls together as **one** set. Use this set also
for any assigned free parameter. Other raw types are unrestricted.

* At j < h accept the full call of vⱼ unless the selected domain argument
  is exactly vⱼ₊₁, or either last variable if j+1=h. Ignore other inputs.
* At a use two choices C₀,C₁, identical on the preceding calls.
  Cₗ also accepts all full calls of vₕₗ and none of the other leaf.
  Add C₀∩C₁ to obtain H.

For a correctly specialized prefix, a last variable passes precisely
when its leaf is accepted. All other arguments can be supplied from
the floor. One step up, rejection is possible exactly if at least one
leaf passes. Each earlier domain flips passage once. Indeed the
specified child is the only rejecting argument, all other slots can
use b, and wrong tags can only pass. This calculation also holds when
type and term slots interleave. A domain before a binder cannot use its
variable, and unrelated slots do not affect the decision. At spine i
the selected domain must be **after** ∀X. Thus the even number of
flips gives passage for each old choice and failure at the intersection.
Each of the i outer domains flips the change. This witnesses L without
H for +, H without L for −. The argument uses the same tables when
the final atom occurs at other sites, since the heads are distinct.

A split transports the two inclusions through e and d by typing and
the free equation. For instance if T lacks −, then e sends S at H into
T at H, hence into T at L, and d returns the input in S at L. This
proves the rule.

## The open package law

Suppose c:∀X.(X→T)→T, d:T→G(T) satisfy

    d(c[X] j)[Y] s = s[X] j

at fresh X,Y and free j:X→T, s:∀Z.(Z→T)→Y independent of c,d.
To force − at T directly,
use rigid atoms a,Y,R, variables x₀,x₁:a and j:a→T, s as above.
Use the least floor containing the b-headed terms and closed under
eliminations and v↦j v at a. In particular j xₗ with any further
spine is outside it. Admit the following sets, allowing everything
elsewhere. Any free parameters of T use further atoms with floor only.

* At a use floor plus x₀, or floor plus x₁. H also allows their
  intersection, the floor.
* At R use just the floor. At Y use the floor plus all s[Z] f except
  those with Z=a and f xₗ=j xₗ for **both** l.

At L neither j xₗ passes T. Follow its result spine, taking R and
floor at every universal and b at each required input. Hence s passes
at L. At a, a passing f must send at least one xₗ into T at L.
But j passes from the intersection into T at H, so c[a] j passes
T at H. Without − it passes at L, where d and s force s[a] j to
pass Y. This contradicts the table.

## Can an extra input force a negative return?

For any template M(X), [insert M(X) at each ∀X](global-one-map.md#carry-an-extra-argument-through-1).
Use a free default of type ∀X.M(X) for compounds if necessary. Write
U=Tᵐ and W=Oᵐ=∀X.M(X)→X. The marked equation returns X, m:M(X)
and j:X→U together. Suppose a type A has maps

    p : A→W       m : M(Q)       l : Q→A       l((p x)[Q] m)=x.

Then A→U ≤ U. Encode f at Q,m with field f ∘ l, and on input x
use the handler ΛX.λm′ j.j ((p x)[X] m′) at answer U.
Taking A=U would contradict the negative cycle obstruction.

**This strategy cannot work.** Independently of c,d, whenever T has
−, no such query can recover U, for any M,Q. Even finitely many
fixed queries, each with its own p,Q,m independent of x, followed
by an arbitrary joint decoder cannot do it.
Give x a separate fresh name in each query. Identifying free names
preserves normal forms. So one name is returned and we may replace
the others by b at their type. This reduces to one query.

Indeed take the negative ∀X and write its marked subtree as
V=∀X.M(X)→B(X). Choose the positive path to X in B. By the
[path calculation](global-order.md#no-negative-return) with fresh
answer R and free neutral wrappers there are

    put_X : X→B(X)      use_X : B(X)→(X→R)→R

with use_X (put_X z) k equal to k z under neutral wrappers.
Use these inside the binder, assuming the proposed query at A=U.

    P x[X] m' = put_X ((p x)[X] m')
    N v k     = use_Q (v[Q] m) (k ∘ l).

Thus N(P x) k gives k x under wrappers. Continue the same path
calculation **outward** from V with this pair instead of the identity
pair. Rename intervening binders fresh and specialize at I=∀Z.Z→Z
on reading. Since V occurs negatively we obtain p':(U→R)→U and
n':U→U→R with n'(p' k) x equal to k x under a nonempty chain.
Now K u=n' u u at u=p' K contradicts finite normal forms at R.
This obstruction does not require the one-map law.

## One type passes all the reader tests

Even W→U ≤ U for **all M** is insufficient. Here is a single
counterexample. It also supports both fields of the
[earlier semantic control](global-map-test.md#a-label-and-one-reader)
with an arbitrary free label. The earlier T itself lacks − as well.
Its negative binders are the unused X in K(A) and the terminal
binder of O. Thus neither carrier admits the one-map equation.

Use the [index C](global-callbacks.md#an-index-type-c) with just one
change. Replace the Boolean argument inside Q(A) by the local selector
Z→Z→Z. Thus

    Q(A)=∀Z.(Z→A)→(A→Z)→Z→Z→(Z→Z→Z)→A      C=∀A.(Q(A)→A)→A.

In eᵢ apply the selector directly. In the predecessor probe supply first
projection at A, and in the bit probe second projection at Church Bool.
The transport of Q leaves the selector untouched. The same two β
reductions therefore give pred(eᵢ z)=z and bit(eᵢ z)=bitᵢ, with
bit₀ true. Now **both quantifiers of C are positive**.

    L=∀Y.(∀X.Y)→Y                R(A)=∀Z.Z→O→A
    Cell=∀Y.Y→R(Y)→Y              T=(C→Cell)→L.

Cell offers none or some[Z] v o with v:Z and o:O, by the respective
handler calls. T has no −. The negative binders are Cell's answer
(only negative uses and the result), O's terminal binder and L's
vacuous X. Put empty equal to the constant none table. With any
fixed index z₀ use

    push(c,k) z = (bit z)[Cell] c (k (pred z))
    tail(k) z   = k (e₁ z)
    store(a,p) k = k (e₀ z₀) [L] a (ΛZ.λv o.p[Z] v o (tail(k)))
    root(t) = t empty
    read(t)[Z] v o k = t (push(some[Z] v o,k)).

For **independent free** a:L, p:R(T), root(store(a,p))=a and
read(store(a,p))=p by the two index equations and η. Thus all
the label and reader calculations apply on constructed stores.
No equation on an arbitrary Church pair follows.

In particular put an arbitrary g:O→T in p[Z] v=g and extract
read(t)[I] id. Mark these programs with M. The open equation gives
W→U ≤ U uniformly. Also, with name(X)[Y] h=h[X], store name(X)
and p[Z] v o=j(o[X]). Use root(t)[Y] (ΛX.s[X] (read(t)[I] id))
for s:∀X.(O→T)→Y. The answer is s[X] (λo.j(o[X])). Under marking
the same calculation returns

    s[X] m (λw:W.j(w[X] m)).

This keeps the type, its arbitrary marker and all queries through W
in the same answer. It still changes the field type from X→U to W→U.

## Checks and remaining question

Run `python3.12 -B experiments/global-feedback/markers.py` (3.12.5,
deterministic). The [probe](../experiments/global-feedback/markers.py)
checks the open calculations, a lost tail, five marker templates with
a wrong default, and a two-wrapper path with a broken private map.
Across 10,180 closed types through ten nodes, the active table tests
on 31,419 routes agree with direct counting. Using only one leaf
head loses the change. Only 88 types have −, and 57 of those pass
the [earlier closed name test](global-signature.md). These are
necessary tests. They give no existence claim.

Lean 4.33.1 via `lake env lean --stdin` in `formal/` checked the two
signed inclusions on F17.Ty for arbitrary application and instantiation
operations, policy-independent typing guards and menus extended by
binary intersections. The assignment gives each index a raw label
and a predicate. The term model, converse and program arguments are
informal. No induction over arbitrary encoders was assumed.

**Open.** Can a solution recover the map on all of X while no finite
list of marker queries at fixed private types recovers U? The path
test alone cannot rule this out.
