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

## Can finite webs bound the carrier?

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
Write !X for the **host type** of pack, using only its indicated tokens.

Take D = !(N→N). Finite partial maps on the naturals give tokens by
packing the assignments ({dᵢ},dⱼ). Two packs are coherent precisely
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

Now L(C p) = p by both η laws. At the entire polymorphic recursor
type take the least fixed point R of the following semantic function.

    H(r) = ΛY.λk t.k[T] id (r[Y] k) (L t).

Here K(Y) = ∀X.(X→T)→(X→Y)→G(X)→Y and R has type ∀Y.K(Y)→T→Y.
Interpret H with L as a free value. Starting with the empty
clique, iterate H and take the increasing union. This is a clique.
Each output token of H needs finitely many input tokens, so the union
is fixed. Hence R[Y] k (C p) = k[T] id (R[Y] k) p for arbitrary k,p
at every Y. This uses the order on traces, without assuming that
pointwise inclusion of functions implies trace inclusion.

Use [Taylor §6](https://www.paultaylor.eu/stable/semsf.pdf#page=12)
for unary totality. More generally take tuples of spaces with any
positive finite arity. A variable carries any relation on the tuple of
clique sets. An arrow sends related inputs to related outputs, and ∀
requires this at all tuples of spaces and all relations on them.

For a related tuple of handlers s : ∀Z.(Z→A)→Y choose the empty
relation at any tuple of Z spaces. **Every** tuple of maps j:Z→A is
then related. Thus s[Z] j must be related for every j, independently
of the relation at A. This condition also suffices. Consequently the
relation at G(A) ignores the relation assigned to A, with its underlying
spaces fixed. Also G(f) preserves relatedness for *any* tuple of raw
stable f, since precomposing the handler as displayed still accepts
every j. This proves the tests for C and L.

For related k,t, instantiate k at T with the empty relation. The
identity and R[Y] k satisfy the two arrow arguments vacuously.
L t is related at G(T) even with the new empty relation at T.
The fixed point equation gives related outputs. This proves the test
for R without assuming R related, or closing the relations under limits.

## An actual failure with pointed candidates

Now restrict unary candidates to sets of cliques containing ⊥, the empty
clique. Arrow and universal interpretations contain ⊥ by induction, so
the usual typing induction still applies. At instantiation the operand's
candidate qualifies. A closed System F decoder must pass this test too.

For a fixed space A write A also for its chosen pointed candidate and set

    η_A(a)[Y] s = s[O] (λ_:O.a),            O = ∀X.X.

Then η_A(a) passes G(A) iff a passes A. Forward, take Y=A and the
uniform handler s[Z] j = j ⊥. It passes since every candidate contains
⊥. This is evaluation at the uniformly empty clique. Backward, use the
constant function at any permitted choice for O.

There is a bad clique in N. On singleton support {x} take the token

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

The identity tokens ({z},z) are mutually coherent, so δ has discrete
range. Distinct b tokens are coherent exactly at opposite sides of one
index. Hence h tokens test x∼x′ only across those sides and are coherent
otherwise. Dropping cᵣ from the output a would reject identical data
when the two inputs b differ. Write field(S) for the pack of h tokens
on a finite set of labelled entries passing all these comparisons.
The type of field depends only on X.

**Finite diagrams.** Enumerate the shapes i of F, each a token over
its minimal finite A support up to renaming. There are countably many
by the web clauses. A token in F(A) has a shape i and a tuple x of
distinct vertices presenting that support in A. Keep all presentations
of this token, including those related by automorphisms. Shapes have
finite arities. These support facts follow by induction. At an arrow
take the union of the supports. At a universal the bound support is
finite and its renamings leave the free support untouched. Passing to
an induced subgraph containing the free support preserves and reflects
the universal test since the inner embeddings preserve and reflect
coherence. This also gives uniqueness of the shape.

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
just rename those actually used. The finite host U(A) uses these two
field layers and the four fixed comparison types, independent of F.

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
three in 256 pointed cases. The script checks ν separately on the three
vertices. These finite checks do not prove the infinite claims.

This rules out a web obstruction of the stated kind, even with the
unrestricted relational tests at G. [Open conversion](../research/problem.md)
still requires actual terms. Can the same constructor and recursor pass
both classes of relations at some finite carrier? No exclusion of all
such solutions follows here.
