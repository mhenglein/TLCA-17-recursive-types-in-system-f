# A coherence-space test of the full open law

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721475848) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c0528d54cdfe4ccf6264b2d40a42c41dff63802a)

**Result of the falsification attempt.** For the fixed positive body
G(A) = ∀Y.(∀Z.(Z→A)→Y)→Y, one finite closed System F type admits
**semantic** maps satisfying the full [Mendler law](../sources/mendler.md)
in the coherence-space interpretation below. The maps also pass all
finite-arity logical relations when every relation is allowed, including
the empty one. Our construction uses graph coding and an external fixed point.
A second, pointed test below rules out this particular decoder as
the denotation of a closed System F term.

## Can a finite type bound the web?

Use [Taylor §§3–4](https://www.paultaylor.eu/stable/semsf.pdf#page=4).
A web is a reflexive undirected graph. A value is a clique. A token
(P,b) of A→B has a finite clique P in A and a token b in B. Two such
tokens are coherent if P∪P′ is not a clique, or if b and b′ are
coherent and b=b′ implies P=P′. Apply a function by retaining the
outputs whose requirements are contained in the input. At ∀X a token
has a finite minimal supporting X-web, up to isomorphism. Its images
must be coherent under every two induced embeddings into a common web.
The same test compares two tokens. This gives countable closed webs.
All examples below use these web clauses. No completeness or
definability theorem about this interpretation is assumed.

First try to break any bound with a universal graph. For general
background see [Boldi, Cardone and Droste](https://doi.org/10.1017/S0960129501003383).
Here the host must be the web of a **finite type**.

Take N = ∀X.(X→X)→X→X. On the discrete web {0,…,n} put

    Sₙ = {({i},i+1) | i < n},       dₙ = (Sₙ,({0},n)).

These are minimal supports. In two copies with compatible step sets
and coherent starting points, coherence propagates along the paths.
If the endpoints coincide, equality propagates backwards by the arrow
condition. Thus both starting points and both step sets coincide.
This verifies self-coherence, also for n=0. For different lengths use
the same start on the longer discrete path. The demands are compatible
and the endpoints incoherent. So the dₙ are pairwise incoherent.

The following notation selects tokens inside ordinary arrow types.
Write e=d₀. Each construction is injective.

    bar(x) = ({x},e)                       in X→N
    pack(P) = ({(P,e)},e)                  in (X→N)→N
    pair(x,y) = ({({x},({y},e))},e)       in (X→Y→N)→N.

On distinct tokens bar reverses coherence. Two packs are coherent
exactly when the union is a clique. Pairs use componentwise coherence.
All three facts follow by the arrow test, including equal inputs.
Write !X = (X→N)→N, using only the indicated tokens for packs.

Take D = !(N→N) = ((N→N)→N)→N. Partial maps with finite domain
on the naturals give tokens by packing the assignments ({dᵢ},dⱼ).
Two packs are coherent precisely
when the maps agree on common inputs. For any countable web, enumerate
its vertices. At vertex i set entry i to 0 and set entry j to 1 for
each earlier incompatible j. This is an induced embedding. Direct image
and inverse image on cliques are stable maps, with singleton requirements.
Their composite back on the source is the identity on **all** cliques.
See also [Taylor §2](https://www.paultaylor.eu/stable/semsf.pdf#page=3)
for the two traces.

## Recursive computation and logical relations

Apply this to G(D), getting u:G(D)→D and v:D→G(D) with vu=id.
These raw maps need not be total. Put

    G(f) p [Y] s = p[Y] (ΛZ.λj.s[Z] (f ∘ j))
    T = G(D)         C = G(u) : G(T)→T         L = G(v) : T→G(T).

Expanding L(C p)[Y] s gives p[Y] (ΛZ.λj.s[Z] (v ∘ u ∘ j)).
Since vu=id, both η laws give L(C p)=p. At the entire polymorphic
recursor type take the least fixed point R of the semantic function

    H(r) = ΛY.λk t.k[T] id (r[Y] k) (L t).

Here K(Y) = ∀X.(X→T)→(X→Y)→G(X)→Y and R has type ∀Y.K(Y)→T→Y.
Interpret H with L as a free value. Starting with the empty
clique, iterate H and take the increasing union. This is a clique.
Each output token of H needs finitely many input tokens, so the union
is fixed. Hence R[Y] k (C p) = k[T] id (R[Y] k) p for arbitrary k,p
at every Y. This uses the order on traces, without assuming that
pointwise inclusion of functions implies trace inclusion.

## Exact test at G

Use [Taylor §6](https://www.paultaylor.eu/stable/semsf.pdf#page=12)
for unary totality with arbitrary subsets. At any positive finite arity a
variable carries a relation Q on tuples of cliques. Arrows preserve
related inputs. At ∀ use **all** tuples of spaces with the following
choices throughout the type.

* Unrestricted allows every relation, including the empty one.
* Pointed requires each relation to contain the tuple of empty cliques
  ⊥. Arrow and universal interpretations then contain ⊥ by induction.

The typing induction works separately for each interpretation. In
particular each permits its own interpreted types at instantiation.
Removing a choice inside an arrow domain can strengthen the outer
test. The two interpretations need not agree.

Write η(a)[Y] s = s[O] (λ_:O.a), where O=∀X.X. At G(A) the exact
relations are as follows, with η applied componentwise.

    unrestricted   {η(a) | a any tuple of cliques of A}
    pointed        {⊥} ∪ {η(a) | a ∈ Q}.

First, every web handler s:∀Z.(Z→A)→Y is uniquely f:A→Y acting by
s[Z] j = f (j ⊥). Otherwise a handler token would have nonempty
Z-support. Put two disjoint copies of the support side by side with
no cross edges. The two finite demands on Z→A are compatible.
Two nonempty Z inputs have nonclique union across the copies, so
those entries are coherent in Z→A by the first arrow clause.
Entries requiring none on one side are covered by coherence within
the other copy. The demands differ but the output token agrees,
contrary to the arrow rule. With empty support, each inner entry
is (∅,a) and the outer trace is exactly that of f. This identification
also commutes with embeddings of A and Y.

Thus G(A) has the web of ∀Y.(A→Y)→Y. Its tokens are nonempty finite
families S of pairwise incompatible finite A-cliques, as in
[Taylor §5.1](https://www.paultaylor.eu/stable/semsf.pdf#page=9).
Indeed a token outputting y must require some (P,y). Otherwise
disjoint copies with every cross edge except between the two y's
conflict. No other output label can occur in its requirements. Identify
the two y's, separate the rest and add every remaining cross edge.
The demands would be distinct and compatible. Conversely requiring
(P,y) for P in such an S passes the two-copy test, using any common
P when the two output images conflict. Two strictly nested families
cannot belong to a clique, as seen at a common y.

One observation distinguishes all cliques. Use the complete answer
web with a vertex for each family S, and f with trace (P,S) for P ∈ S.
This is a clique by incompatibility within S. For a value t at G(A)
the observation t[Y] s contains S exactly when some member of t is
a subset of S. Its minimal elements recover t. Observing η(a) gives
f(a).

Use one such observer per component. Choose the answer relation

    unrestricted   B = { (fᵢ(aᵢ))ᵢ | a any tuple of cliques }
    pointed        B = {⊥} ∪ { (fᵢ(aᵢ))ᵢ | a ∈ Q }.

The handlers are related. In the first case all outputs qualify.
In the second, related j send ⊥ into Q. Thus for related t the tuple
of observations belongs to B. Membership supplies a single witness
tuple a, or the bottom case. Injectivity now gives t=η(a), or t=⊥
since observing ⊥ gives ⊥. Conversely any related handler accepts
the constants at a by choosing the empty relation at O in the first
case, or by a ∈ Q in the second. Pointed tests also accept ⊥.

## Why the same maps pass one test and fail the other

Unrestricted G ignores the assigned relation at A. Since G(f) sends
η(a) to η(f a) even for raw f, C and L preserve all these relations.
For related k,t instantiate k at T with the empty relation. The
identity and R[Y] k qualify vacuously and L t is still related at G(T).
The fixed point equation proves relatedness of R without assuming it
or requiring limit closure.

Now use pointed unary candidates. There is a bad clique in N. On
singleton support {x} take the token

    ({(∅,x)},({x},x)),       giving ν[X] f z = z ∩ (f ⊥).

The token passes the two-copy web test. Equal images agree. For distinct
images the inner identity tokens are coherent and distinct. On the
complete web {a,b,c}, choose the candidate {∅,{a,b},{b,c}}, f constant
{b,c} and z={a,b}. The result {b} fails. Hence the constant map with
value ν fails D, already on the empty input. Call it d.

In contrast **u sends every clique into the pointed candidate for D**.
Each token in its image has output d₀. Every application therefore gives
⊥ or {d₀}, the entire trace of the Church zero ΛX.λf z.z. Both pass.
Take x=η_D(d). Then x fails T while t=η_D(u x) passes T. But

    L t = η_T(v(u x)) = η_T(x)

fails G(T). This refutes this decoder for every embedding using the
displayed packing. Pointed and unrestricted quantification give different
input tests under arrows. Passing the latter does not imply passing both.

**Test for every carrier.** For any actual solution c,d of the
[one-map equation](global-one-map.md) at any closed V put

    w a = c[O] (λ_:O.a)       h t = (d t)[V] (ΛZ.λj.j ⊥).

Then h(w a)=a on every clique. Both maps preserve the pointed relations,
since the uniformly empty argument is related. Moreover w sends **all**
tuples of cliques into the unrestricted relations at V. Indeed O has
empty unrestricted relation by instantiating at the empty relation,
so arbitrary constant functions qualify. Thus the image must contain a copy of the
whole clique space via stable maps. No tokenwise inclusion is assumed.

## Does requiring uniformity in a free type fix the web test?

Even before totality, there is a stronger control. For one free type A
there is one finite U(A) whose web receives **every** System F type
F(A) by induced embeddings natural under all embeddings of A. We give
the coding because an arbitrary enumeration of the vertices of A would
break this claim.

**Compare only matching fields.** Use labels r=(i,s) with index i
and side s=0,1. Take m=2i+s. In N→N use lᵣ=({dᵢ},dₛ) and cᵣ=({dₘ},dₘ).
The l labels conflict exactly for opposite sides at the same index.
The c labels are distinct and mutually coherent. For data x:X define

    δ(z) = bar(({z},z))
    a = pair(cᵣ,x)      b = ({lᵣ},δ(a))      h(r,x) = ({b},a).

Identity tokens are mutually coherent, so δ has discrete range.
Distinct b tokens are coherent exactly on opposite sides of one index.
Thus h tests x∼x′ across those sides and is coherent otherwise.
Dropping cᵣ from the output a would reject identical data at different
inputs b. Write field(S) for the pack of h tokens on any finite set of
entries passing these comparisons. Using right-associated pairs, the
finite type of the whole code is U(A) below. All abbreviations expand
to arrows and N.

    X×Y = (X→Y→N)→N      J = N→N      V = J×X       Δ(X) = (X→X)→N
    Field(X) = !((J→Δ(V))→V)
    Data(A) = !A × !Δ(A) × !((J×A)→N) × !((J×Δ(A))→N)
    U(A) = Field(Field(Data(A))→N).

**Finite diagrams.** Enumerate the shapes i of F, each a token over
its minimal finite A support up to renaming. There are countably many
by the web clauses. A token in F(A) has a shape i and a tuple x of
distinct vertices presenting that support in A. Keep all presentations
of this token, including those related by automorphisms. Shapes have
finite arities. To check support, induct with all free variables.
At a variable take the vertex itself, at an arrow take the union over
the finite demand and output. For ∀Z take the free supports of a
representative. Renaming Z leaves them unchanged. Restriction to any
induced subweb containing them preserves the minimal Z support and the
two-copy test by induction on the body. Conversely every token from a
subweb uses only vertices there. Two representatives of the same token
differ only by a Z-isomorphism, which still identifies the restrictions.
Thus the least free support and the token restricted to it are unique.
Its presentations differ by the finite group preserving that token.

For fixed shapes i,j the table of equalities and adjacencies between
x and y determines coherence. It describes their union up to isomorphism,
and F acts by induced embeddings. Call each table giving incoherence
forbidden. There are finitely many per pair.

Use four comparisons on A vertices. Across sides 0 and 1 these are
adjacency, equality, nonadjacency and inequality respectively.

    x       δ(x)       bar(pair(cᵣ,x))       bar(pair(cᵣ,δ(x)))

Use two distinct coherent c labels in these last two tests, one per
side, so bar compares distinct tokens. Give all four a common data
type by pairing four packs, a singleton at the selected position and
empty elsewhere. The all-empty tuple is a dummy.

* L(x) is a field with a left entry for each position p and test kind,
  indexed by (p,kind), carrying that test on xₚ. Add a dummy left entry
  at an unused index.
* For a table M, W(y,M) is a field with right entries. At each pair
  p,q enter the required equality or inequality and the required edge
  or nonedge on y[q], indexed by p and the respective test kind.

L and W are distinct even for empty supports. They are coherent exactly
when the table matches. Thus their bars are coherent exactly on mismatch.

**Outer field.** Encode a token of shape j by one further field.
For each presentation y include bar(L(y)) on the left at j. For
every i ≤ j and every forbidden table M for i,j include bar(W(y,M))
on the right at i. All entries fit in a finite set. Internal comparisons
succeed by reflexivity of the source token. Comparing two encodings
rejects exactly a forbidden table between them, including at equal
shapes. The left entries recover the shape and all presentations, so
the map is injective. Nothing uses names of ambient vertices. Embeddings
just rename those actually used. The host U(A) is independent of F.

Direct and inverse images are uniform. Restricting the result to a
smaller web commutes with each operation because the code uses exactly
the source support and commutes with renaming. In particular the raw
split and fixed point argument works with F(A)=Φ(A,U(A)). Every stage
is uniform and restriction commutes with the union. This last argument
concerns webs, without a totality claim for arbitrary Φ.

## Checks and limit

Run [coherence.py](../experiments/global-feedback/coherence.py) with
`python3.12 -B`. It checks 75,823 pairs of path embeddings, 2,592
label cases (144 failures without distinct output labels), 119 forbidden
tables for five shapes, 19,761 comparisons and 132,545 renamings. The
finite handler test has no failures in 4,096 unrestricted cases and
three in 256 pointed cases. All 56 two-vertex demands with nonempty
support pass the disjoint-copy test and fail with all cross edges.
It also checks ν on the three vertices
and the observer on 878 cliques with 307 answer tests. These finite
checks do not prove the infinite claims.

This rules out a web obstruction of the stated kind, even with the
unrestricted relational tests at G. [Open conversion](../research/problem.md)
still requires actual terms. Can the same constructor and recursor pass
both classes of relations at some finite carrier? No exclusion of all
such solutions follows here.
