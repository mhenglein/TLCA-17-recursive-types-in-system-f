# A diagonal test for the recursive branch

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7723456520) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f523ee197a6ce0f38ce427943d26f3b18d1bc9ab)

**Informal result.** One finite System F type and one typed recursor
admit the same semantic constructor for every policy in the test below
whose nonempty menus have least members. The type can realize a strict
chain of retractions of length ω₁. Thus a countable bound on such
growth fails. At one menu of just two choices **no constructor at
all** works with this recursor. The test below asks what an arbitrary
recursor must recover when those choices disagree.

## What the branch must return

Use the optional field some(o) = ΛY.λf y.f o with default m₀ = ΛY.λf y.y.

    O = ∀Z.Z                           M = ∀Y.(O→Y)→Y→Y
    Φ(A) = ∀Y.(∀Z.M→(Z→A)→Y)→Y
    Step(T,Y) = ∀X.M→(X→T)→(X→Y)→Y
    c : ∀X.M→(X→T)→T                   R : ∀Y.Step(T,Y)→T→Y
    R[Y] g (c[X] m j) = g[X] m j (λx.R[Y] g (j x)).           (1)

In System F the equation is open βη at fresh X,Y,m,j,g. The path
to A in Φ crosses two domains. A [Mendler solution](../sources/mendler.md)
at Φ gives (1) with c[X] m j = C (ΛB.λs.s[X] m j). Use the original
recursor at Y with step

    ΛB.λi r p.p[Y] (ΛZ.λm f.g[Z] m (i ∘ f) (r ∘ f)).

At i = id the recursive argument is exactly R[Y] g. Conversely,
fix m₀ in c and take d t[Y] s = R[Y] (ΛX.λm j k.s[X] j) t.
These solve the [one-map equation](global-one-map.md), hence give
a uniform recursor by that construction. This converse needs **typed**
closed terms. An equation on packed inputs alone says nothing directly
about a free p on the same carrier.

## What every decoder must expose

Use the [structural graph model](arbitrary-carrier.md#interpretation-and-assumptions)
on graphs closed under entailment. Candidates contain the empty graph ⊥.
Write A ⇒ B for graphs sending each member of A into B. Fix countably
many [wide selectors](carrier-amplification.md#which-choices-can-change)
as private labels. Allow any menu W(b) of candidates at each private b.
All other labels, including O, admit all candidates. Choose the widths
above the type operands of the finitely many programs under test,
including the helpers below. No compound operand can specialize to such
a label. A variable uses its assigned choice. The conclusions only need menus
on closed graphs. Take intersections and inclusions on these graphs.

Write J for the graphs passing T and L for those passing O. In particular

    o ∈ L   iff   o[z] ∈ ⋂ W(z) for every legal z.

Use the full set of closed graphs for the empty intersection.
At **label** O one may test a universal at any candidate, including
ones quite different from L. For any legal b let box_b(x)[z] return
x at b and ⊥ elsewhere. Then box_b(x) ∈ L iff x ∈ ⋂ W(b).

Suppose c,R pass their types and (1) holds on legal labels and arbitrary
closed graphs m,j,g. A typed solution implies these hypotheses by
[conversion](../formal/FrontierResearch/Diagonal/Sound.lean). Let

    g_b[z] m j k = j at b and ⊥ elsewhere       D_b = R[O] g_b
    B_b = {⊥} ∪ ⋃ {Q ⇒ J | Q ∈ W(b)}.

Then D_b sends J **onto** B_b. Use answer B_b in the test of R.
The step passes by definition. Every map j in the union is recovered
at c[b] m₀ j, independently of the choice witnessing passage. For
a nonempty menu this includes ⊥. For an empty one D_b must be
constantly ⊥ on J. The same maps work across all these policies.

These graph operations use [private keys](../formal/FrontierResearch/Diagonal/Code.lean).
For box with variable b, union the outputs x for each legal label
whose key occurs in both b and z. Thus one output token needs only two
keys and one token of x. The test for g_b needs one key. Unions preserve
closure. The [graph interpretation](../formal/FrontierResearch/Tags/Meaning.lean)
of the typed terms, including R below, gives closed graphs with finite
support per token without any recursive definition of R.

## Force a strict increase

Fix b with least choice Q. Write A ≤ B for retraction by graph maps,
with identity required on A.

* **Q ≤ J.** Send x to c[b] (some(box_b(x))) ⊥. Use R[O] at answer Q
  and the step returning (m[O] id ⊥)[b]. Here m uses answer L,
  so its output passes O and evaluation at b gives a member of Q.
* **(Q ⇒ J) ≤ J.** Now B_b = Q ⇒ J, so use the section and D_b above.
* **J has a map without a fixed point.** Set σ t = c[b] m₀ (λ_.t).
  Take as answer at O all unions of the first n points of a sequence
  of distinct [private points](../formal/FrontierResearch/Tags/Witness.lean),
  for n ≥ 0. These unions are closed and include ⊥. Successor s always
  supplies point zero and supplies point i+1 on seeing key i. Each token
  needs at most one key. The step g[z] m j k = s(k ⊥) passes since ⊥
  belongs to every choice. Thus r = R[O] g satisfies r(σ t) = s(r t)
  on J. No finite prefix equals its successor.

Suppose e:J→Q and a:Q→J satisfy a(e t) = t on J. Put
ℓ q = σ(D_b(a q) q) and t = c[b] m₀ ℓ. Then ℓ maps Q into J and t
belongs to J. But ℓ(e t) = σ(ℓ(e t)), impossible. Hence J ≰ Q.

For each countable ordinal i choose an injection of its predecessors
into the private labels. At the label for j < i put the earlier Jⱼ
as the only choice. Use {⊥} at unused private labels. Define Jᵢ as
the interpretation of the **same** T in this policy. Transfinite
recursion now gives Jⱼ ≤ Jᵢ and Jᵢ ≰ Jⱼ for every j < i < ω₁.
A label may be reused at different stages. The policies need not be
nested. The order here compares graph retractions.

## A finite type that meets this test

Adapt the [reader construction](global-map-test.md#a-label-and-one-reader).
Write f⋆p = f ∘ p.

    P(A) = O→A                     K(A) = ∀X.M→(X→O)→P(A)→A
    H(A) = ∀B.(B→A)→(A→B)→B→K(A)→A
    T = ∀A.(H(A)→A)→A

For f:B→A, d:A→B and w:H(B) use the following System F terms.

    move(f,d,w)[Z] v b a k =
      f (w[Z] (d ∘ v) (b ∘ f) a (ΛX.λm u p.d (k[X] m u (f⋆p))))
    E[X] m u p[A] h = h (ΛB.λf d a k.k[X] m u (q⋆p))
        where q t = f (t[B] (λw.d (h (move(f,d,w)))))
    I(a,k) t = t[A] (λw.w[A] id id a k)      for a:A and k:K(A).

Here E takes m:M, u:X→O, p:P(T). For V r = (r→r→r)→r use
pair x y = λd.d x y, projections π,ρ and duplication δ. Define

    (D t o)[r] h = π (t[V r] l)
    l w = pair (π (w[r] δ ρ (t[r] h) (ΛX.λm u p.p o)))
               (h (move(π,δ,w))).

Then D(E[X] m u p) = p. The first projection delivers the requested
p o at r with handler λw.h (move(π,δ,move(δ,ρ,w))). Expanding move cancels
both changes, including the argument at K, by πδ = ρδ = id and both η
rules. Also move(id,id,w) = w, so I(a,k) on E returns k[X] m u (I(a,k)⋆p).

    R[Y] g t = I(a,k) t t                     A = T→Y
    a t = g[O] m₀ (λo.o[T]) (λo.o[Y])
    k[X] m u s t = g[X] m j_t (λx.s (u x) (j_t x))
        where j_t x = (D t) (u x).

Thus R[Y] g on E[X] m u p gives the right side of (1) with
j x = p (u x). In particular s (u x) = I(a,k) (j x).
Supplying the parent t here in place of the child j x breaks (1).

## Exactly which menus admit the following graph?

At every legal b take

    c[b] m j = E[b] m box_b (λo.j(o[b])).

Because box_b(x)[b] = x, (1) holds on arbitrary inputs at all legal
labels. To type c[b], take **any** X in W(b), m passing M and j in X ⇒ J.
The reader sends L into J since o ∈ L implies o[b] ∈ X. Independently,
the type of E[b] gives, writing M also for its interpretation,

    for every Q in W(b),  E[b] ∈ M ⇒ (Q ⇒ L) ⇒ (L ⇒ J) ⇒ J.

Use this implication at the **least** Q. Then box_b ∈ Q ⇒ L. The
conclusion J is independent of Q. We never need box_b ∈ X ⇒ L for
a larger X. An empty menu requires no test there. Thus one graph works
across all the policies used for the chain. It even works under the
unrestricted policy, where every menu has least member {⊥}.

Conversely let W(b) be nonempty. Apply I to c[b] m₀ ⊥ at label O.
Use as answer ⊥ and all records λl.l z u with legal z and u sending
some choice at z into L. Take seed ⊥ and step returning that record
of z,u. For each legal z and each Q in W(z) this step receives
u ∈ Q ⇒ L, so Q itself witnesses admission of the output.
Records are closed by graph abstraction on the finite applications.
The equation for I on E gives the record of b,box_b.
Records are nonempty and injective by application to constants and
projections. If the constructor passed, some Q in W(b) would therefore
satisfy Q ⊆ ⋂ W(b). Such a choice is least.

## Two choices force recovery below every passing value

Take one private b. Write [a,d] for the union of two independent
private points. Use three distinct keys a,d,e and put

    W(b) = { {⊥,[a,d]}, {⊥,[a,e]} }          y = [a].

All other labels allow all candidates. Then L is downward closed
under graph inclusion, since every intersection is {⊥}. Although y
belongs to neither choice, it is a subset of both [a,d] and [a,e].
It is supplied as a raw term input. Its status as a label is irrelevant.

For **any solution**, the image of t ↦ D_b t y on J must be exactly
the downward closure of J. For t ∈ J the test at answer B_b forces
D_b t ∈ B_b. Thus either D_b t [a,d] or D_b t [a,e] belongs to J,
giving one inclusion by monotonicity. Conversely fix any
v ∈ J and closed w ⊆ v. Let j x give w on key a and v on either key
d or e, unioning the outputs. Each token needs just one positive key.
We have j ⊥ = ⊥ and j [a,d] = j [a,e] = v, so t = c[b] m₀ j passes.
Now (1) gives D_b t = j on all inputs, hence D_b t y = w. This
direction uses the equation in addition to typing.

For any **syntactic** solution this image strictly contains J. Use
v = c[O] m₀ ⊥ and w = c[⊥] m₀ ⊥ with the empty graph as raw tag.
Then w ⊆ v by monotonicity and v passes. Test R at O with the answer
allowing ⊥ and exactly the records λl.l z of legal labels z. The step
returning this record of its tag passes. At w, [open conversion on
arbitrary graphs](../formal/FrontierResearch/Diagonal/Sound.lean) gives
the record of the illegal empty tag. This proves w ∉ J. The argument
requires more than an equation restricted to legal tags.

### Every constructor fails with the displayed R

For the R built from E above, **D_b t y ∈ J for every t ∈ J**.
In I(a,k) for R[O] g_b use A = J ⇒ ({⊥,y} ⇒ J) as the answer at
the unrestricted label T→O.
The seed and all branches off b give ⊥. At b the step on any t ∈ J
returns (D t) ∘ u. Here u sends one choice into L. Graph application
is monotone, so both u y and u ⊥ lie in L. Since D t sends L into J,
the step passes. Apply I(a,k) t to t. This test of I uses its own
answer A. It does not require g_b to satisfy an extra step condition.

Here J fails downward closure even without assuming any syntactic c.
Take v = E[O] m₀ ⊥ ⊥ and w = E[⊥] m₀ ⊥ ⊥. Again w ⊆ v and v ∈ J.
Test I at label O with answer {⊥} ∪ {λl.l z | z a legal code}.
Use seed ⊥ and k[z] m u p = λl.l z. For every legal z and every
choice there, this lies in the answer regardless of m,u,p. The open
equation for I on E gives I(⊥,k) w = λl.l ⊥. Applying to a nonempty
constant separates this from ⊥, and identity separates it from every
legal record. Thus w ∉ J. This R admits no semantic c even with (1)
restricted to legal labels in this one policy.

## A separate syntactic check

Even without the model, suppose a closed c solves (1) with this R.
Specialize X = T, m = m₀, j = id. Reduce the left side only at the
head, leaving Y,g free. Every g starts in the seed or k in a full
call returning the atomic Y. Each head β step copies, discards or
substitutes into whole calls. It cannot reduce inside one of their
arguments before g reaches the head. No further elimination accepts Y.
Thus by [uniqueness of normal forms](diagonal-argument.md#normal-forms)
the surviving call must have tag T and first map convertible to id.
The seed uses O ≠ T. The step supplies (D t) ∘ u, with t:T and u:T→O
possibly involving Y,g but independent of the fresh input x:T.

Put S p = E[O] m₀ id p. Since D(S p) = p, take

    put f = S (f ∘ D t)                  get v = (D v) ∘ u.

Then get(put f) = f on free f:T→T. With fresh h:T→T put
l v = h (get v v) and z = l (put l). This gives z = h z, impossible
for finite βη normal forms. This argument works with any intermediate
type in place of O if the first map factors as p ∘ u and the reader
can store every f ∘ p. No such factorization is known for general R.

**Checks and gap.** Run `python3.12 -B experiments/global-feedback/evaluation.py`.
The [probe](../experiments/global-feedback/evaluation.py) checks the open
reader, recursive branch, section and postcomposition. It rejects parent
reuse and recovery without the identity premise. In the two-point
powerset model 159 nonempty menus have a least choice and 96 lack one.
On the critical pair y ⊆ [a,d], enumeration gives zero factorizations
through a downward closed two-element domain and six when the domain
contains only bottom and the top of the square. These checks do not
prove the graph or ordinal arguments. Can another finite carrier recover
the whole union B_b uniformly, including all the values below passing
ones in this test?
