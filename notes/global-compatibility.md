# Compatibility at one answer

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7719288799) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3db4f6df1b6e782e2991f38164471791daa2eecd)

## Test before implementation

[Condition (3)](global-map-test.md#a-necessary-test-at-every-carrier)
asks for a single permitted set of indices whose child families all
have passing upper bounds. Its operations must work independently of
all menus. Can the depth of this test, or the need to combine failures
at different answers, exclude every finite carrier?

First challenge the depth argument on the ordinary iterator. Then try
to defeat even the arbitrary-family test by combining all the needed
answers inside one handler, adapting [C110](simultaneous-retractions.md).
Test terms on free arguments and test projections on actual finite
families. Check where closure of the predicates is used. To reach the
[open equation](global-one-map.md), a witness would still need a
closed System F decoder, or a negative argument must exclude all types
and programs.

## Outcome

**One finite type with a closed, typed encoder satisfies (3) on all
the stated menus and arbitrary families of closed graphs.** No
downward closure of a candidate is needed. The proof is informal.
It uses a graph handler fixed *before* knowing the failed observations.
Thus (3) alone cannot give a negative answer to TLCA 17. The
stronger two-contribution test (4) below rules out every decoder
for this encoder. It uses an uncountable family of predicates.

### A finite encoder

Use the [numerical model](global-map-test.md#a-necessary-test-at-every-carrier)
with every candidate allowed at tag ⊥. Candidates contain ⊥. A test at
a tag uses the same graph for every permitted candidate there. Graphs
are ordered by inclusion. All graphs below are closed under entailment.
Use the following System F types and terms.

    V(A) = ∀B.(B→A)→(A→B)→B
    K(A) = ∀X.(X→V(A))→A
    N    = ∀A.K(A)→A

For f:B→A and g:A→B define transport of v:V(B) and k:K(A) by

    M(f,g,v)[D] u l = v[D] (g ∘ u) (l ∘ f)
    H(f,g,k)[X] t   = g (k[X] (λx.M(f,g,t x))).

They give V(A) and K(B) respectively. For w:N set

    L(k,w)[B] f g = w[B] (H(f,g,k))
    c[X] j[A] k   = k[X] (λx.L(k,j x)).

So L(k,w):V(A) and c:∀X.(X→N)→N. The same raw formulas apply to
graph parameters. No identity about a decoder is assumed.

### Target

Fix a nonzero tag b with menu consisting exactly of Q(S) for S in
a nonempty family of subsets of ℕ, where Q(S) contains ⊥ and the
[private points](../formal/FrontierResearch/Tags/Witness.lean) xᵢ for i in S.
Let J be the closed graphs passing N. A family is compatible when a
single graph in J contains every graph in the family. Define

    mᵢ(v) x = v if x has key i, otherwise ⊥
    B(b) = c[b] ⊥                  Aᵢ(v) = c[⊥] (mᵢ(v)).

Given any families Uᵢ, the condition in question is

    {B(b)} ∪ {Aᵢ(v) | v ∈ Uᵢ, i ∈ ℕ} is compatible
      iff some permitted S has Uᵢ compatible for every i in S.     (3)

The reverse implication follows from typing alone, as in the
[original proof](global-map-test.md#a-necessary-test-at-every-carrier).
For i in S pick an upper bound yᵢ in J, elsewhere greatest. Let j x
be the union of yᵢ over keys present in x. Only the values j ⊥ = ⊥
and j xᵢ = yᵢ for i in S need to pass N. Then c[b] j is a passing
upper bound by monotonicity. Both kinds of contributions pass individually
by using any permitted choice at b and the bottom-only one at ⊥.

### One fixed handler

Suppose t in J is an upper bound on the left. We will extract one graph
yᵢ above each Uᵢ, then force all the yᵢ for one S to pass N.

Use a graph with a record slot * and countably many other slots.
Pack values by returning each at its own key and taking unions for
multiple keys. Write qᵢ for projection by application to the corresponding
private point. Reserve one extra key by shifting the indices. Set

    εᵢ(u) = pack with slot i equal to λh.u and all other slots ⊥
    Pᵢ(h)(q) = qᵢ h             Pᵢ(h) ∘ εᵢ = id.

Take the following single graph k. Pair(z,p) = λl.l z p here.

    (k[z] p)* = Pair(z,p)
    (k[z] p)ᵢ = λh.h[z] (λx.M(Pᵢ(h), εᵢ, p x)).

Every operation has finite support per token. In a packing take one
key and the support for the selected entry. A union of closed graphs
is closed. Projections use fixed points. For application take the
support of one arrow and the finitely many supports for its input
list. For abstraction at a token, fix the hull of its input list and
take the support of its output token in the body. Thus [closedAbs
and eval](../formal/FrontierResearch/Tags/Meaning.lean) apply. No
candidate occurs in k.

For any graph h the cancellation is exact on arbitrary inputs.

    H(εᵢ,Pᵢ(h),k)[z] p = h[z] (λx.M(Pᵢ(h),εᵢ,M(εᵢ,Pᵢ(h),p x)))
                      = h[z] p.

Expanding the two M operations precomposes u and postcomposes l with
Pᵢ(h) ∘ εᵢ. Graph η removes all wrappers.
In particular L(k,w)[r] εᵢ (Pᵢ(h)) = w[r] h.

### Read a record before choosing the tests

Take the answer tag ⊥ with predicate allowing q if q* is ⊥ or any
Pair(z,p) for legal z and closed p. This makes k pass at K of that predicate.
Thus (t[⊥] k)* is ⊥ or a pair. Since t dominates B(b), this slot
dominates a pair whose first entry is b. Apply the first selector.
The tag is at least b. Only b among the legal tags contains its key.
Hence the result is Pair(b,p₀) for one p₀ independent of later tests.

Apply the second selector. From t ≥ Aᵢ(v) and the formula for c we get

    p₀ xᵢ ≥ L(k,v)            for every v in Uᵢ.

Define yᵢ[r] h = (p₀ xᵢ)[r] εᵢ (Pᵢ(h)). By cancellation and graph η
we have yᵢ ≥ v **as graphs**, even on arguments outside typing tests.

### Choose a test for each failing bound

Assume every permitted S contains some i with yᵢ outside J. For
each failing i fix one answer tag rᵢ, permitted candidate Dᵢ and
passing handler hᵢ:K(Dᵢ) with yᵢ[rᵢ] hᵢ outside Dᵢ.
At tag ⊥ now take the single candidate A given by

    q* ≠ Pair(b,p₀)
    Pᵢ(hᵢ)(q) ∈ Dᵢ             for every failing i.

It contains ⊥ since b is nonzero. For each failing i, εᵢ maps Dᵢ
to A and Pᵢ(hᵢ) maps A to Dᵢ. Other projections of εᵢ are bottom.
This makes the i-th output of k at hᵢ legal on all permitted inputs.
Indeed M(Pᵢ(hᵢ),εᵢ,–) maps V(A) to V(Dᵢ) by precomposing the supplied
functions. Then apply hᵢ at the same input tag and candidate.

The record slot is legal too. A forbidden pair would force exactly
b and p₀ by applying both selectors. Thus p₀ would have to send Q(S)
into V(A) for some permitted S. Pick a failing i in S and test
p₀ xᵢ at rᵢ,Dᵢ with εᵢ and Pᵢ(hᵢ). Its result yᵢ[rᵢ] hᵢ fails Dᵢ.
So k passes K(A). But t[⊥] k has the forbidden record, a contradiction.
This completes (3), including empty child families. If the empty set
is a permitted choice, the reverse implication already applies.

The fixed k matters. A product built only after choosing hᵢ can change
p₀ and hence the very bounds yᵢ whose failures selected those hᵢ.

### How far this reaches

At the [ordinary iterator](global-map-test.md#try-to-break-3) the depth
test alone already fails to distinguish the carrier. Start with leaves
{⊥} and {greatest} and build (3) upwards on any finite tree. Even
that iterator gives the specified truth value. To see the hard direction
take s[z] f = Pair(z,f). At answer tag ⊥ use the least candidate D
containing every Pair(z,f) with f sending some allowed choice at z
into D. Take the intersection of all such candidates. Monotonicity
makes D exactly the set of these pairs and ⊥. Thus s passes. A passing
upper bound t gives t[⊥] s in D. At any parent a bound in D for these
observations must be a pair with the parent's label by the first
projection. The second projection at each selected point gives a bound
in D on all that child's observations. This follows directly from
c₀[X] j[⊥] s = s[X] (λx.(j x)[⊥] s). At a bad leaf the observation is
greatest, which cannot be in D since every pair sends ⊥ to ⊥.
The converse is the same typing argument as above. This explains why
the original counterexample uses children failing at different answers.

At N the fixed handler also gives a useful bound for **arbitrary**
menus at b. Suppose j is a closed graph. If some permitted Q at b
is mapped into J on closed inputs then c[b] j passes by typing.
Conversely suppose no such Q exists, and countably many bad inputs
vᵢ with j vᵢ outside J collectively meet all the choices. Then c[b] j
fails. Use t = c[b] j in the argument above. Its record directly gives
p₀ x = L(k,j x), so yᵢ built from p₀ vᵢ is exactly j vᵢ. Choose one
failure per vᵢ and repeat the forbidden record argument. No separation
of the vᵢ by graph keys is needed. In particular this covers every
countable nonempty menu, even with uncountable domains.

## A stronger test with only two contributions

Now allow any nonempty menu at b. **Every** solution of (1) at any
T, with J the passing graphs at that T, must satisfy

    {c[b] ⊥, c[⊥] id} compatible
      iff some permitted Q has a closed f ≥ id in Q ⇒ J.        (4)

Both contributions pass separately. In one direction c[b] f gives
the bound. In the other, use the [same decoder test](global-map-test.md#a-necessary-test-at-every-carrier)
at answer ⊥ with s[z] f = Pair(z,f). Permit ⊥ and exactly those
pairs at legal z with f taking some permitted choice there into J.
The answer dominates Pair(b,⊥) and Pair(⊥,id) by (1). Its two
projections give exactly b and some f ≥ id.

For choices Q = {⊥,v} the right side is simply that one v has a
passing upper bound y. Take f x = x ∪ y. At the particular N,c above,
(4) holds for **every countable menu** of such choices. Index them by
i. From a passing upper bound t on the left use the fixed handler
and extract yᵢ as before using p₀ vᵢ instead of p₀ xᵢ. Now t ≥ c[⊥] id
gives yᵢ ≥ vᵢ. If all fail, forbid the record and test one failure per
slot i as above. This excludes every choice and gives a contradiction.

**The same N,c fail (4) on an uncountable menu of such choices.**
This rules out any decoder for this c even though (3) always holds.
We first build answer predicates that cannot all use one intermediate
predicate, then force that situation if the left side were to fail.

### A family of answers

Write [keys] for the union of the private points of those keys.
Inclusion between such unions is exactly inclusion of key sets.
Use distinct keys throughout, with only countably many names needed.
For each binary stream i let Dᵢ consist exactly of the following
graphs for n in ℕ, the nine points and the messages specified below.

    ⊥,  Lₙ = [base,l,leftₙ],  Rₙ = [base,r,rightₙ]
    Cₗ = [base,l,capL,all leftₙ],   Cᵣ = [base,r,capR,all rightₙ]
    E₀ₙ = Lₙ ∪ Rₙ    ∪ [edge₀]
    E₁ₙ = Lₙ ∪ Rₙ₊₁  ∪ [edge₁]
    E₂ₙ = Lₙ ∪ Rᵢ₍ₙ₎ ∪ [edge₂].

Also put the nine points [t] in every Dᵢ for t in

    F = {base, l, r, capL, capR, edge₀, edge₁, edge₂, left₀}.

There is **no** candidate A with closed graph maps eᵢ:Dᵢ→A,
gᵢ:A→Dᵢ for all i such that t ∈ gᵢ(eᵢ [t]) for every t in F.
In particular, no single A has every Dᵢ as a retract, even if the
identity is required only on members of Dᵢ.

Indeed, for each i,t choose a finite list Uᵢₜ witnessing the output
token t. By [application](../formal/FrontierResearch/Tags/Meaning.lean)
and [Fits](../formal/FrontierResearch/Model.lean) this means

    arr(Uᵢₜ,t) ∈ gᵢ        and        Uᵢₜ ⊆ eᵢ [t].

There are only countably many tuples of nine lists since tokens are
finite trees. Two distinct streams i,j share a tuple. For each t take
the arrow in gᵢ and the **same list** Uⱼₜ in eⱼ [t]. This proves
t ∈ gᵢ(eⱼ [t]) directly, without assuming equality of the embeddings.
Thus gᵢ ∘ eⱼ sends Dⱼ into Dᵢ and preserves each marker wherever
present by monotonicity. Any closed graph containing t contains [t].

Every vertex, edge and cap retains base and at least one other
marker. Its image cannot be a single marker or a message. The
cap markers thus fix both caps. Lₙ lies below Cₗ and E₀ₙ, whose
image must be an equality edge. The only possible image of Lₙ
containing l below both is a left vertex. Similarly on the right.
The equality edges force a common index map, left₀ fixes zero, and
the successor edges force this map to be the identity. The last
edges then imply i = j. Messages use disjoint keys, so they cannot
affect this argument.

### One bad input per choice

Fix distinct nonzero tags a,b. Use fresh private keys for messages.
Include in Dᵢ exactly the messages msg(j) with j ≠ i.

    msg(j) = [header, bit(n,j(n)) for every n]
    v_y[D] u l = l y                 k⋆[X] p = (p ⊥)[a] id id
    test(h) iff for each t in F, t ∈ h[⊥] (λ_.v_([t])).

At a allow exactly the Dᵢ. At b allow exactly {⊥,zᵢ} for all streams i.
The graph zᵢ[u] h returns msg(i) when u contains the key of a and
test(h) holds. Otherwise it returns ⊥. Allow all candidates elsewhere.
Each output token needs one key and nine successful applications,
each with finite support. No interpretation of N enters these graphs.

For every i, k⋆ passes K(Dᵢ), since p ⊥ passes V(Dᵢ) and one may
test it at a,Dᵢ with both identities. Also k⋆ passes test since at
each marker the output is [t]. No passing graph at N can dominate zᵢ.
Its output at a,Dᵢ,k⋆ would have to dominate msg(i) in Dᵢ. This is
impossible by the header and the signed bits. So (4) has false right
side. The zᵢ are distinct, and no countable set of bad inputs meets
all these choices.

Yet c[b] id passes N and bounds both contributions. Fix any answer
tag, permitted A and passing k:K(A). We claim some L(k,zᵢ) passes
V(A). Otherwise choose a failing test for each i. It must be at a
since all other legal tags give ⊥. At a,Dⱼ with maps f:Dⱼ→A and
g:A→Dⱼ the only possible nonempty output is msg(i). Thus failure
forces j = i and test(H(fᵢ,gᵢ,k)). Expanding this test gives

    t ∈ gᵢ(eᵢ [t])    for each t in F, where
    eᵢ y = k[⊥] (λ_.M(fᵢ,gᵢ,v_y)) = k[⊥] (λ_.v_(fᵢ y)).

The abstraction defining eᵢ is a closed graph by the finite support
rules above. It uses only application, abstraction and fixed graphs.
For y in Dᵢ, v_y passes V(Dᵢ), so M transports it to V(A) and k at ⊥
gives eᵢ y in A. These simultaneous maps contradict the preceding
argument. Thus choose i with L(k,zᵢ) passing. Since L(k,⊥) = ⊥,
the map λx.L(k,x) sends {⊥,zᵢ} into V(A), so k[b] on that map
passes A. The index can depend on A and k. This proves the claim
for every answer without choosing a single index that works for all.

## Checks and remaining question

Run `python3.12 -B experiments/global-feedback/compatibility.py`.
The [script](../experiments/global-feedback/compatibility.py) typechecks
c and normalizes the two-slot transport with open types and handlers.
It checks the last transport identity on a free argument and tests a wrong
insertion. Of 960 failure tables,
24 separate two independent tests from one shared test. It searches
for monotone maps subject to the nine key conditions on finite orders
with two to four indices, omitting messages and the last successor.
Only identical codes work in 336 ordered comparisons. Dropping the
colour marker admits a false pair. Two controls check 1,679 successful
finite applications with shared lists and 32,768 cases of the message
test. These checks do not prove the infinite statements.

**Gap.** Can failure of c[b] id at an arbitrary T force simultaneous
maps of this kind? The deduction above uses the specific shape of
V and K. It leaves the global question open.
