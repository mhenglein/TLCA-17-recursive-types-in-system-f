# Tests for equality of answer predicates

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7720198901) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/5d84a80d41a2c330305b0dc25b90c1b887346a88)

**Main result.** The [least fixed point for the one-map body](#a-retraction-into-a-finite-type-for-the-one-map-body)
retracts into a finite iterator in the numerical model. The maps use
an infinite graph construction. Transferring the constructor loses
distinct inputs. The full System F question stays open.

## Route before implementation

The [two-input test](global-compatibility.md#a-stronger-test-with-only-two-contributions)
requires one upper bound to work across a whole menu. The nine-input
example blocks a simultaneous recovery of the answers through a common
candidate. Does it also block *checking* which candidate is in use?
Try to transport both membership and nonmembership through the same
answer, without extracting the original elements.

First seek one closed type P such that maps into P distinguish any
two candidates in the reverse order. Test the construction on a chain
of finite observations. A missing bound, a test not supported on finite
inputs, or a wrong direction of inclusion would break the argument.
Then test whether exact recognition can supply the two programs in
[the one-map equation](global-one-map.md). A raw graph is not
automatically a System F term.

## A single finite type for all points

In the [numerical model](global-map-test.md#a-necessary-test-at-every-carrier)
with any menus and all candidates at ⊥, there is a **fixed closed
System F type P** with the following property. For every closed graph
x there is a closed graph uₓ independent of the menus such that

    uₓ y passes P  iff  y ≠ x                       (closed y).

This is an informal graph argument. In particular, for arbitrary
candidates B,D on closed graphs, writing ⇒ for the semantic arrow,

    (B ⇒ P) ⊆ (D ⇒ P)  iff  D ⊆ B.                         (5)

Indeed if x belongs to D but not B, uₓ refutes the inclusion.
The other direction is contravariance. As usual identify a type with
its passing closed graphs at the current policy.

### A bounded chain with a missing limit

Use the types

    O    = ∀Z.Z
    Step(R) = ∀X.(X→R)→(X→R)→((X→O)→R)→R
    P    = ∀R.R→Step(R)→R.

Write [keys] for a union of [private points](../formal/FrontierResearch/Tags/Witness.lean).
Use distinct keys l,p,q and two sequences bᵢ,aᵢ (i ≥ 0), all disjoint.
Write ∅ for ⊥ and ⊤ for the greatest graph. For a graph r let cut(r)
be [p] when r has p, otherwise ∅. Set

    fᵣ y = r         if y has any bᵢ
           cut(r)    if y has l but no bᵢ
           ∅         otherwise
    gᵣₙ y = cut(r)   if y has some bᵢ with i < n, otherwise ∅
    hᵣ v = cut(r)    if (v [l])[⊥] has p, otherwise ∅
    wₙ[R] r k = k[⊥] fᵣ gᵣₙ hᵣ
    w⁺[R] r k = k[⊥] (λ_.r) (λ_.r) (λ_.r).

All tests are positive. The first line for fᵣ can be unioned with
cut(r) when l is present since cut(r) ⊆ r. Each output token uses
a finite witness. [Application and abstraction](../formal/FrontierResearch/Tags/Meaning.lean)
preserve this property and closure. Put w∞ = ⋃ₙ wₙ. It has the
same formula using unrestricted i in g. The chain is increasing, so
each finite application witness at the union occurs at one stage.
Also w∞ ≤ w⁺ pointwise and hence as graphs by η.

Both w⁺ and every wₙ pass P. For w⁺ use any candidate at ⊥.
For wₙ choose X = {⊥,[l,bₙ]} there. Then fᵣ gives only ⊥ or r on X,
and gᵣₙ gives ⊥. If v sends X into O then (v [l,bₙ])[⊥] is ⊥ by the
bottom-only choice. Since [l] ≤ [l,bₙ], hᵣ v is ⊥ as well.

To refute w∞ at answer tag ⊥ take

    R = {⊥,⊤} ∪ { [a₀,…,aₙ₋₁] | n ≥ 0 },      r = ⊤.

Only ⊤ in R contains p, and it contains q. Put ν y = ⊤ if y has l,
otherwise ⊥. Define k[X] f g h ignoring X by unioning these outputs.

* Give ⊤ if q occurs in g ⊤, in h ν or in f y for some fixed input y
  with no bᵢ (range over all such closed y).
* Give [a₀,…,aₙ₋₁] whenever f [l] and h ν contain p, and g [bᵢ]
  contains p for every i < n.

The first test is a union over a fixed set of inputs. It does not test
absence in a varying graph. Each prefix uses only finitely many
applications. In particular k is a closed graph.

For passing f,g,h at any permitted X the only possible failure is
unbounded prefixes without the first output. No closed member of X
can then contain a bᵢ. Its g value would have p, hence be ⊤, forcing
q in g ⊤. Nor can it contain l, since f would similarly give ⊤ on
a member with no bᵢ. Thus ν takes X into O, so h ν is in R. Its p
forces q, a contradiction. This proves k passes Step(R).
At fᵣ,gᵣ∞,hᵣ the first output never fires and every prefix does.
Their union is outside R. This proves w∞ fails P in every policy.

### The test for x

Exhaust x by increasing finite token lists Lₙ, where Lₙ is x
intersected with the first n tokens in an enumeration of all tokens.
On input y union wₙ for all Lₙ contained in y. Also give w⁺ when
y contains any token outside x. The latter is a positive test on y,
using x as a fixed parameter. These operations have finite support
per token, including when x is infinite. Abstract over y to obtain uₓ.
For a strict subset of x the stages form a nonempty finite initial
segment starting at n = 0. At x they give w∞. Outside the downset
of x the result is w⁺. This includes x = ⊥ and x = ⊤.

## One common answer for simultaneous tests

Let a binary stream i index an interval [Lᵢ,Uᵢ] of candidates, by
inclusion on closed graphs. Endpoints can coincide. Set

    C(A,B) = the two fields B→A and (B→P)→A
    H(A)   = ∀B.(B→A)→((B→P)→A)→P.

For any such family there is one candidate A and fixed raw
graph pairs fᵢ,gᵢ with

    (fᵢ,gᵢ) passes C(A,B)   iff   Lᵢ ⊆ B ⊆ Uᵢ.               (6)

Use disjoint keys to define enc(d,i,y) as the union of the points for
the header d, bit(n,i(n)) for all n, and data(t) for each token t in y.
Use two different headers. These are nonempty and injective in all
fields. Each output token needs at most one input token. Put

    fᵢ y = enc(0,i,y)               gᵢ v = enc(1,i,v).

Take A to contain exactly ⊥, fᵢ y for y in Uᵢ and gᵢ v for v in Lᵢ ⇒ P,
over all i. The two conditions are B ⊆ Uᵢ and (B ⇒ P) ⊆ (Lᵢ ⇒ P).
This proves (6) by (5). In particular **all** the incompatible
[answer predicates](global-compatibility.md#a-family-of-answers)
Dᵢ fit at once as singleton intervals. No projection A→Dᵢ is given.
The fields compose in System F. For f,g at C(A,B) and u,v at C(B,D),
the pair f ∘ u, f ∘ v has C(A,D). This composition discards g.

### One graph, even for an uncountable menu

Fix a nonzero tag b. There is one graph s, independent of the
intervals and policy, which fails H(A) just when some candidate
permitted at b lies in one of the intervals. On legal tags it
returns ⊥ away from b by testing for b's private key. At b its
output s[b] f g fails P exactly on the pairs (fᵢ,gᵢ).

Here are the finite tests needed to implement this claim. Read the
stream from the bit keys in f ⊥. Call a prefix available when all
its bits occur. For each token, membership in fᵢ or gᵢ depends on
a bounded prefix of i. Indeed [abstraction](../formal/FrontierResearch/Tags/Meaning.lean)
at token t looks for cod(t) in the output on the fixed hull of dom(t).
Only finitely many private points can contain cod(t). To see this,
follow the result branches down to ground in cod(t). A [private token](../formal/FrontierResearch/Tags/Witness.lean)
of greater depth would still have to entail ground by the result
part of `view`, contradicting `noGround`. Thus only finitely many
bit positions matter.

Give w⁺ for any contradictory bits, or when f or g has a token
that is absent from the corresponding required graph on a sufficiently
long available prefix. For each n give wₙ when an available prefix of
length at least n determines all required tokens in the first n
positions of both graphs and those required tokens are present.
Take the union, including w₀. This uses only positive finite tests
on the varying arguments. An outside token is checked against the
**prescribed** graph determined at that token by the finite prefix.
If w⁺ does not fire, unbounded stages mean exactly one full stream
and both graph equalities. Bounded stages give a passing wₙ. This
proves the claim by (6).

It matters that b is fixed here. An unrestricted search over all
tags would always find a member at ⊥. The next construction admits
variable tags, including ⊥.

## A fixed finite test with the carrier itself as parameter

We can remove even the semantic parameter A for the two map tests.
Use the extra argument o:O as a report of the bits of a stream.
Read its bit keys at o[⊤]. **Every** stream is available at every
policy. A graph that returns its bits on presence of the ground token
and ⊥ otherwise passes O because [no legal tag contains ground](../formal/FrontierResearch/Tags/Witness.lean).
Other graphs in O are allowed too.

For any finite type T with candidate J use the finite interface

    Test(T) = ∀X.(X→T)→O→P.

There are two fixed raw operations independent of T,J and the policy.
Given b,j they take a tag z, map u and report o. The first uses
the stream in o to check z = b and u = j. The second checks z = b
and u ≥ j. **Their output fails P precisely on a successful check.**

In detail, let the bits describe two tables of token membership.
Use the prefix construction above with bit keys read from o[⊤].
Compare the first table to both b and z and the second to u.
For each equality, a present token against a zero bit gives w⁺.
A one bit in the first n positions requires the corresponding token
for stage n. Also compare the second table to j, using both rules
for the exact test, but only the zero-bit rule for the upper test.
Conflicting bit keys give w⁺, and stage n always requires a prefix
through n positions of both tables. Missing bits forever prevent
unbounded stages. Thus an invalid report cannot cause failure.
Each token event is positive and finite in **all** varying inputs.

Writing W(b) for the menu at b, for every legal b and closed j,

    exact(b,j) fails Test(T) iff ∃Q ∈ W(b). j ∈ Q ⇒ J
    upper(b,j) fails Test(T) iff ∃Q ∈ W(b), u ≥ j. u ∈ Q ⇒ J.   (7)

In one direction read the failed application. In the other, use the
reported tag and map themselves and give the two tables in O.
The statements include empty menus.

For a solution of [equation (1)](global-one-map.md), the right sides
are respectively equivalent to

    c[b] j ∈ J
    c[b] j has a passing upper bound.

Indeed run the [recording decoder](global-map-test.md#a-necessary-test-at-every-carrier)
on c[b] j or its bound. At exact input the record is (b,j). In the
second case the output dominates Pair(b,j), which is nonempty even
on two bottom inputs by applying to ⊤. A legal tag above a nonzero b
must equal b. If b = ⊥ every candidate is permitted at ⊥ too. The
other projection gives u ≥ j. The converses use typing and monotonicity.
At nonzero b and j = id this captures the right side of
[condition (4)](global-compatibility.md#a-stronger-test-with-only-two-contributions).

### Diagonal control

The same report for just one graph gives a raw operation N with

    N x passes T→O→P   iff   x does not pass T.

Use the signed bits in o[⊤] as a **single** table. At stage n
check the indicated positive tokens in both x and y. Give w⁺
on any conflicting bits or token against a zero bit on either side.
This is uniform in x and y. It never queries absence from either
input. It differs from fixing x in uₓ, which could use its complement.
Thus N x y o fails P exactly for a correct report of x = y.
Consequently **no** graph takes inputs of type T→O→P to T and
reflects membership on all closed inputs, even at one fixed policy.
Otherwise compose it with N to obtain a graph F complementing J.
In this model application by every closed graph is finitary by its
finite arrow lists. Hence v = λx.F (x x) exists by [finAp and
closedAbs](../formal/FrontierResearch/Tags/Meaning.lean) and
v v = F (v v), impossible for this F. This also excludes an open
split of that negative type into T, since the decoder would reflect
membership on arbitrary inputs.

This check would be misapplied to (1). There the desired encoding
takes a **successful** map test, hence a *failure* at Test(T), to a
member of J. It does not embed Test(T) into T.

### What a decoder must supply

Put R = O→P. A solution of (1) must supply **one closed term**
E : Test(T)→T→R that extends every test along c, with

    E s t        = d t[R] s
    E s (c[X] j) =βη s[X] j.

This identity holds on arbitrary raw inputs in the model. In fact
even separate graph extensions of every passing test, agreeing on
all inputs at legal tags, would already force exact reflection.
If c[b] j passed without a legal choice for j, exact(b,j) would be
a passing test by (7). Its extension on c[b] j would have to pass
R, yet on the correct report in O it gives w∞. This is a contradiction.

The same argument does not exclude a passing upper bound, since
w⁺ passes above w∞. Nor does (6) supply the required extension.
Recovering v in B from fᵢ v through a common A by maps A→B for the
nine-marker family would contradict the [shared answer obstruction](global-compatibility.md#a-family-of-answers).
And a decision in the model to use a particular pair fᵢ,gᵢ is not
a typed program selecting it.

## What a single finite type can say about the fixed point

Here is a control for the **whole** problem of separating finite
types from the semantic fixed point. Take any positive System F
body Φ. Fix the policy and any external parameters. Let J be its
least fixed point on all bottom-containing predicates of closed graphs.
It is the intersection of all A with Φ(A) ⊆ A.
Indeed positivity gives monotonicity by induction, reversing inclusion
in arrow domains. Thus Φ(J) ⊆ J, so Φ(J) itself is one of these A
and J ⊆ Φ(J). No iteration bound or continuity of Φ is assumed.

There is a finite type and one raw graph r, independent of the
policy, with **exact** membership on every closed x. Write
Pair(a,b) = λl.l a b, using both selectors to detect equality.

    R = O→P
    V = ∀A.(Φ(A)→A)→(A→R)→R
    r(x)[z] k n o = N (Pair(id,N x)) (Pair(k,n)) o
    r(x) passes V   iff   x ∈ J.                              (8)

Indeed a failed application needs k = id and n = N x by the signed
report. These are legal at A precisely when Φ(A) ⊆ A and x ∉ A.
Conversely every such A can be chosen at ⊥ and the exact pair can
be reported in O. Thus the semantic fixed point is a uniform
**preimage** of a finite type, including for the one-map body
G(A) = ∀Y.(∀X.(X→A)→Y)→Y.

Even carrying x intact does not fix the problem. In r(x)[z] k n o
also union in λD y h.x when z contains ground. Call the modified
graph r′(x). This changes no legal-tag test. At arbitrary closed
inputs we have an exact raw inverse

    π t = (t[⊤] ⊥ ⊥ ⊥)[⊥] ⊥ ⊥,     π (r′(x)) = x.

Indeed w⁺, all wₙ and their union give ⊥ on these last three arguments.
But **no** monotone inverse on all raw inputs sends all passing V
values into J when ⊤ ∉ J. One passing upper bound for all r′(x)
returns w⁺ plus the same ground-triggered branch with x = ⊤.
An inverse must send that bound to ⊤. In the case G, ⊤ fails G(J)
by testing the bottom-only answer at ⊥ with the bottom handler.
This rules out such an inverse for this encoding.

The graph operations are semantic. Neither (8) nor a raw inverse
identifies J with the interpretation of V. Thus proving that the
fixed point cannot even be recognized through a finite type is
unavailable as a global obstruction.

## A retraction into a finite type for the one-map body

For G we can do better than (8). Let J be the least fixed point
of G and I = ∀A.(G(A)→A)→A its ordinary iterator. There are uniform
**raw graph maps** e:J→I and d:I→J with d(e x) = x on *every* closed
graph x, including graphs outside J. The reverse equation fails.

    G(f) x [Y] s = x[Y] (λZ j.s[Z] (λv.f (j v)))
    e₀ = ⊥
    eₙ₊₁ x [a] k = k (G(λy.eₙ y [a] k) x)
    e = ⋃ₙ eₙ                       d t = t[⊥] id.

The chain increases by monotonicity. The successor expression commutes
with its union. Each output token of the expression uses finitely
many tokens of the graph parameter by [finVal](../formal/FrontierResearch/Tags/Meaning.lean).
Take a common stage for these finitely many witnesses. Thus the
successor formula holds with e on both sides. This infinite union
is external to System F.

The map d passes by choosing J at ⊥ and using G(J) ⊆ J. For e put
S = {closed x | e x passes I}. It contains ⊥ since e ⊥ [a] k = k ⊥.
At any legal answer a,A and passing k the map λy.e y [a] k sends
S into A. The displayed G(f) sends G(S) into G(A) for each such f,
by composing the supplied maps pointwise. Thus G(S) ⊆ S and J ⊆ S.

### Why the open graph identity holds

Put pₙ = d ∘ eₙ. Then p₀ = ⊥ and pₙ₊₁ = G(pₙ). Each pₙ ≤ id by
monotonicity and G(id) = id by η. To prove the reverse bound at the
union, let the height of a token be zero at ground and one plus the
maximum height of its immediate children at an arrow. For every
closed x and t ∈ x we claim t ∈ pₙ x once n exceeds its height.

Use [graph η](../formal/FrontierResearch/Model.lean). To test a token
t at x, apply x to the hull of dom(t) and test cod(t). Repeat once
for the next argument. Write Y and s for these two hulls. To keep
the test true at pₙ₊₁ x it suffices that

    s′ = λZ j.s[Z] (λv.pₙ (j v))   contains s.

Since s′ is closed under entailment, it suffices to retain each
generator u in dom(cod(t)) of s. Apply the same two tests at u,
obtaining Z and j. By monotonicity it suffices that λv.pₙ (j v)
contains j. This graph too is closed, so take any generator w in
dom(cod(u)) of j. Let v be the hull of dom(w). Since w ∈ j, we
have cod(w) ∈ j v. Whenever such generators exist,

    height(cod(w)) ≤ height(w) < height(u) < height(t) ≤ n.

Indeed cod never increases height, and a domain child strictly
decreases it. The induction hypothesis at j v gives cod(w) ∈ pₙ (j v),
as required by η at w. An empty domain list gives the empty hull
and no generators, including at ground. Finally d(e x) = ⋃ₙ pₙ x
by finite support. This proves d ∘ e = id as graphs by η.

### Why this still loses the input

Transferring the constructor to I gives

    c[b] j = e (λY s.s[b] (d ∘ j)).

There can be no decoder satisfying (1) for this c. Indeed d ⊥ and
d(e ⊥) both equal ⊥, but e ⊥ ≠ ⊥ by using a constant nonempty k.
The two constant maps returning these different elements of I
therefore give the same encoding at b. A raw handler returning the
map distinguishes the required outputs. This uses conversion on
arbitrary closed graphs, without assuming the raw handler is typed.

Thus the actual direction of the retraction matters. The finite type
contains a copy of J. The one-map problem requires recovery of maps
landing in **the entire finite type**.

## Checks and open step

Run `python3.12 -B experiments/global-feedback/uniform.py`. The
[script](../experiments/global-feedback/uniform.py) checks all
bottom-containing subsets of cubes with one to three b keys and
the l key. At three keys the counts of supporting subsets drop from
16,256 to 56 to 2 to 0 as the forbidden prefix grows. It checks
9,600 finite handler cases, including a broken escape, and 16,384
comparisons of candidates. It checks the two field types and the
open extension calculation assuming (1). The 131,072 report cases
include conflicting and incomplete codes. Among 73,728 menu cases
on the two-key cube, 6,850 admit an upper map but not the named one.
All 8,000 monotone tables on three optional points give the same
fixed point by the report condition and by iteration. A nonmonotone
control breaks the fixed point claim. Direct evaluation at four
stages checks 33,489 pairs of tokens and a separate family requires
one more stage per added layer through eight levels. These finite
experiments do not establish the infinite statements.

**Open.** Can any finite T and closed c admit such a uniform extension
for all answers? The fixed answer R gives necessary tests. The full
law needs the extension at arbitrary fresh Y. A count of predicates
that a single answer can distinguish cannot on its own supply the
missing obstruction.
