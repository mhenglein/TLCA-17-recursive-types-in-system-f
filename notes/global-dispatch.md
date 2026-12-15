# One failed observation under many changes of the menu

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7724794733) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/12a416e9d09dca2c138273e6c4c0ad1b40f18648)

**Informal result.** For the fixed positive body below every finite
carrier must meet the [joint occurrence condition](#a-necessary-shape-for-every-finite-carrier).
It requires a shared argument for two mixed variables. The condition
in one direction also applies to every split of [H(T)](../research/claims/C100.md) into T.

For the new body two constructor calls with the same map must differ
on the full menu. Removing **any one Q(P)** makes both pass. There
are strictly more Q(P) than graphs. One argument in a failed observation
must lose membership under that many separate deletions. Even after
one deletion no formula of the stated class picks a successful choice.

A finite typed control reproduces these changes, including the open
recursive equation on its test inputs. It fails on a free child map.
This separates a limit of the test from the [original question](../research/problem.md).

## First try to carry a whole family of handlers

For V(A) = ∀B.(B→A)→(A→B)→B, put

    K₀(A) = ∀X.(X→V(A))→A         Fam(A) = ∀B.(B→A)→(A→B)→K₀(B)
    N = ∀A.Fam(A)→A
    pull(h,i,r)[C] u v = h[C] (i ∘ u) (v ∘ r)
    c[X] j[A] h = h[A] id id [X] (λx.ΛB.λi r.j x[B] (pull(h,i,r))).

Thus i:B→A and r:A→B transport h:Fam(A) into Fam(B). Can one k:Fam(U)
at a closed U replay **every** h by polymorphically assigning it
m:A→U, n:U→A with pull(k,m,n) = h? Even requiring equality only on
passing inputs is too strong.

Use the [numerical model](global-domains.md#model-and-requirement).
G is the set of graphs closed under entailment. A candidate is any
subset containing bottom. Legal tags are ⊥ and countably many private points. At each tag z
test all choices in its menu W(z). The tag ⊥ serves all compound types.
It and all unspecified tags admit all candidates.
Let h[B] f g [X] p = g(f ⊥). This one graph passes Fam(A) at every A.
At tag ⊥ for A the programs for m,n get the same raw inputs regardless
of the predicate. At total, m takes all G into U. At bottom-only,
n takes U into {⊥}. Take B at ⊥ too. Use f constant with nonbottom
value, g identity, X at ⊥ and p bottom. This is a passing call at
total A,B. Its result is nonbottom. Yet k[B] (m ∘ f) n [X] p passes
at **bottom-only B**, so must give ⊥. This rules out that replay
scheme. A decoder need not exhibit m,n.

## A fixed body and a varying menu

Use the [branch law](global-evaluation.md#what-the-branch-must-return)
with two payload alternatives and a default. Use the [existing H](../research/claims/C100.md)
and write Pack(A) = ∀Y.(∀X.(X→A)→Y)→Y.

    O = ∀Z.Z                     P(X) = ∀Z.Z→X
    K(A,B) = ∀X.(X→A)→(X→B)→P(X)→B
    H(A) = ∀B.K(A,B)→B           U₀ = H(O)          L = U₀→O
    M = ∀Y.(U₀→Y)→(L→Y)→Y→Y     Φ(A) = ∀Y.(∀X.M→(X→A)→Y)→Y
    R[Y] g (c[X] m j) = g[X] m j (λx.R[Y] g (j x)).                  (1)

M is independent of A, so the derivation from the full Mendler equation
is unchanged. The carrier T and both closed programs can vary. Write
J for the interpretation of T in the current menus. Use the fields

    m₀[Y] f g y = y       left(u)[Y] f g y = f u       some(l)[Y] f g y = g l.

For nonzero z with nonempty menu, the [decoder test](global-domains.md#model-and-requirement)
and field projections give

    c[z] m₀ p ∈ J   iff   ∃Q ∈ W(z). p maps Q into J                    (2)
    c[⊥] (left(u)) ⊥ ∈ J   iff   u ∈ U₀
    c[⊥] (some(l)) ⊥ ∈ J   iff   l ∈ L.

For the latter lines test R at tag ⊥ with answer U₀ or L. Have the
step return m[⊥] id ⊥ ⊥ or m[⊥] ⊥ id ⊥ respectively. Each recovers
its field on raw graphs by (1). We can test O via constant functions
U₀→O since ⊥ passes U₀.

### Detect a missing candidate at H(A) for every A

Fix independent private token keys. Let m be a single private point
with key t. Let p₀[z] x = m. Use disjoint [records](global-domains.md#one-input-against-a-whole-family)
row(v,i) and rec(j,p). For each subset P of G use the candidate Q(P)
consisting of exactly

* ⊥, m and one row (v, bit of v ∈ P) per v ∈ G,
* the graphs m ∪ rec(j,p) for all pairs except (id,p₀).

For the unions here, encode records on keys disjoint from t. Take
the union of private points for a header, a bit if needed, and a key
for each token present in each graph field. Distinct slots and tokens
use distinct keys. This code is injective, nonempty and unchanged on
its own keys by adding m. By [private token independence](../formal/FrontierResearch/Tags/Witness.lean)
we have Q(P) ⊆ Q(P′) iff P = P′. Candidates impose no closure on
sets of whole graphs.

Vary just one tag a. At a offer {⊥}, G and Q(P) for P in any subfamily
S ⊆ 𝒫(G). At tags y₀,y₁ always offer {⊥}, G and all Q(P) of the
respective group i, the bit of ⊥ ∈ P. Use the graphs

    k⋆[z] f j p = m, also unioning rec(j,p) on the key of a in z
    uᵢ[B] h     = h[a] ⊥ id p₀   on the key of yᵢ in B and
                                  the key t in h[⊥] ⊥ ⊥ ⊥
                = ⊥              otherwise.

All gates use positive token tests. These and the record operations
need only finite support per output token, preserved by [application
and abstraction](../formal/FrontierResearch/Tags/Meaning.lean).

For **any** A, uᵢ passes H(A) iff all of group i belongs to S.

* At B = {⊥} the gate stays off for a passing h since its test call
  is legal. At B = G every output passes. At B = Q(P) with P present,
  the call at a is legal using that same Q(P), which contains m.
* For missing P in group i, use B = Q(P) at yᵢ. Then k⋆ passes K(A,B).
  A bad call would require exactly j = id and p = p₀ at a. Its choice
  X must contain m, by testing p₀ on ⊥, and satisfy X ⊆ Q(P).
  Neither extreme qualifies and the only possible Q(P′) is absent.
  But k⋆ enables the gate and the displayed call yields the forbidden
  graph m ∪ rec(id,p₀).

The gate at {⊥} matters. Also, a previous variant that asked the test
handler itself to fail at B = G could never work.

At two fresh tags dᵢ give the sole choice G minus a record of uᵢ.
Let lᵢ u[z] return the record of u at dᵢ and ⊥ elsewhere, by key
as above. Only the candidate tests equality. Thus

    lᵢ passes L   iff   some member of group i is absent.             (3)

## Require a choice on the very same map

Make two copies of the [paired records](global-domains.md#one-input-against-a-whole-family)
with group bit i. Each row has records x(i,q,h,0), x(i,q,h,1), where
q is a pair of a number key and an arbitrary graph and h ranges over G.
At b₊ allow ⊥ with exactly one record per row, for all such selections.
At b₋ allow the same sets with **one extra** record completing a pair
at any one row. At a further tag e give just two alternatives {⊥,v₀}
and {⊥,v₁} for distinct private points. By (2), applying c[e] m₀ to
a map sending these points to v,w and ⊥ to ⊥ gives a graph in J iff
at least one of v,w belongs to J. Call this operation OR.

Use the fixed [formula report menu](global-domains.md#separators-defined-by-formulas),
including its equality and inequality tests. Use as extra predicate
slots any countable family with **uniform** positive and negative
graph tests into J across all S. For example take all closed types
with the two open syntactic retractions in (5) of that note. The
syntax is independent of S, though the interpreted sets may change.
The report menu itself is fixed before any of the solutions. As there,
enumerate the formulas with these slots and obtain P,N uniformly in
q and S. No symbol for S or the new menus occurs in those formulas.

Write z = x(i,q,h,0) and w = x(i,q,h,1). Use one graph j throughout.

    j ⊥ = ⊥
    j z = OR(N q (h z), c[⊥] (some(lᵢ)) ⊥)
    j w = OR(P q (h z), c[⊥] (some(lᵢ)) ⊥)
    t₊ = c[b₊] m₀ j               t₋ = c[b₋] m₀ j.

In each complete group exactly one bit per row works. In an incomplete
group both work everywhere. Which bit works may change with S.
By (2) and (3), t₊ always passes J and t₋ passes iff S ≠ 𝒫(G).
The corresponding decoder returns exactly j on both by (1).

Whenever at least one group remains complete, no formula above defines
a set A containing a whole allowed choice and contained in {x | j x ∈ J}.
Use the index q for that formula with its graph parameters and h = id
in a complete group. If z is selected then z ∈ A. If w is selected
then P q z passes, also giving z ∈ A. Thus j z must pass, contradicting
the negative test. This covers every single deletion, including at b₋.
The claim allows bound subset quantifiers and arbitrary graph parameters.
It depends on the stated restriction on free predicates.

### What one failed test must see

Put κ = |𝒫(G)| > |G|. Fix **one** failed observation of t₋ at full S.
Follow the result of each arrow and body of each universal to a variable,
fixing the passing argument at each arrow and tag and choice at each
universal witnessing failure. This list is finite by syntax. It says
nothing about the total number of possible observations.

Apart from finitely many P, deleting Q(P) at a preserves every choice
on this list. Keep each chosen **subset of G** fixed. Even if one was
originally computed as J at the full menu, at an unrestricted tag the
old subset remains legal independently of the new J. Hence the raw
arguments, intermediate outputs and terminal variable predicate are
unchanged. If every argument still passed, unfolding the arrows and
universals along this very list would again end with the same rejected
graph. Since t₋ now passes, some argument has lost membership. By finite union
one fixed argument does so for κ different single deletions.

Also, one argument loses membership on a family cofinal in
{S ⊆ 𝒫(G) | |S| < κ} ordered by inclusion. Otherwise each argument
has a set of size < κ above which it always passes on these S.
Take their finite union with the finitely many required indices of the
observation. This proper S preserves the failed observation. The two
arguments need not be the same.

## A necessary shape for every finite carrier

Follow arrows through their results and universals through their bodies
to get one spine. Each arrow domain starts a child spine. The root is
positive and each child reverses sign. A binder is mixed if its variable
occurs in its body after both even and odd numbers of domain crossings.

**Any closed finite T with an open split H(T) into T must have a
negative spine with an immediate argument using both a mixed variable
bound on that spine and a mixed variable bound on a positive ancestor
spine.** Uses can be anywhere inside the argument, free relative to it.
For (1) we need this **and** the condition with the signs exchanged.

Keep just a, y₀,y₁ and dᵢ as special tags. All other menus are
unrestricted. Every menu now has a least and greatest choice, unchanged
by deletions. If E,D split H(T) into T then E u₀ passes exactly when
u₀ passes H(T), by typing and D(E u₀) = u₀ on raw graphs. Hence this
fixed graph passes at full S and fails on deletion of **any** P from
group zero. There are more such P than graphs, by Cantor on G minus
one point. For (1) the two fields in (2) give one graph changing in
that direction and another in the opposite direction by (3).

Call the sign of the desired inner spine s. At s nodes the graph
fails at full S and passes after deletion. Thus for the split case
s is negative, since the root is positive and passes at full S.
For the graph built from l₀, s is positive.

At a nonmixed universal and fixed tag test just the least choice if
all uses are positive relative to the binder, greatest if all are
negative. Either suffices for a vacuous binder. This follows by
monotonicity in the free variable, reversing inclusion in arrow
domains. Universal bodies take intersections over a fixed menu in
each model. The simplification is an equality of predicates. Make
this replacement **before** choosing failed observations, throughout
the tree. At each surviving tag the extremum is identical in both
models and independent of every earlier choice.

Assume the specified pair never occurs. Descend the syntax, keeping
more than |G| deletions. The current graph and all earlier choices
of sign s are fixed. Earlier choices of the opposite sign may vary by
index, only at mixed binders. For each index compare the same assignment
of old variables at full and after that deletion. The direction of
change reverses at each child.

Choose a failed observation on the failing side for each index.
Keep more than |G| indices with the same raw graph arguments and tags.
Indeed there are at most |G| finite lists of these, and a union of
|G| sets of size at most |G| has size at most |G|. Raw evaluation makes
the terminal graph common. Nonmixed choices are fixed by the tags.
We have **not** thinned to common assignments of mixed variables.

* At sign s let I be the earlier binders that still vary and N the
  new binders that still vary. Every member of I is mixed on an
  opposite-sign ancestor. Every member of N is mixed on this spine.
  Thus each immediate domain has free variables disjoint from I or
  disjoint from N, since meeting both would give the forbidden pair.
  For example X→Y can depend on both variables, but a one-sided X or
  Y already has its fixed extremum at the common tag.

  In the full model, changing assignments outside the free variables
  preserves the interpretation by induction on the type. Take the
  N choices from **one** observation and keep the I choices of each
  index. Each domain test agrees with the donor if disjoint from I,
  and with the recipient if disjoint from N. The argument graphs are
  common, so all still pass. The terminal rejection is preserved the
  same way since it tests a single variable. Discard finitely many
  deletions hitting a newly fixed choice. In each smaller menu some
  supplied argument now fails.
* At the opposite sign use the failed observations in the smaller
  menus. Their new mixed choices can vary. All remain available in
  the full menu. There the current graph passes, so some supplied
  argument must fail.

Keep more than |G| indices using the same argument position. Descend
to it, retaining only the variables in scope there. The argument graph
is common and the direction of change reverses as required. A finite
type cannot support this descent.

In U₀ the negative spine K(O,B) binds X and its argument X→B uses
both mixed variables. In L the signs reverse. The condition alone
does not force unbounded depth. It excludes the
[C108 example](predicate-choices.md#reading-the-signs) directly.
There the outer A is absent from V→V, and the O binders inside V
are one-sided. That example passed two separate binder tests and
was already excluded by a logical complexity bound.

## A finite control with the same changes

Take as common predicate slots all closed types with uniform positive
and negative tests into **L**. These also qualify in the solution above
by its embedding of L. The control will meet the separator conclusion
for this common language. It need not handle all extra slots available
for a hypothetical solution.

    F = Pack(Pack(L))            D = O→F
    W = ∀A.(D→A)→(∀X.M→(X→D)→A)→A
    E d[A] f k = f d             empty o = o[F]
    read t = t[D] id (ΛX.λm p.empty)
    c[X] m j[A] f k = k[X] m (read ∘ j)
    base d = g[O] m₀ (λo.o[W]) (λo.o[Y])
    R[Y] g t = t[Y] base (ΛX.λm p.g[X] m (E ∘ p) (base ∘ p)).

These are closed System F terms with base local to R. Since
read(E d) = d and R[Y] g (E d) = base d, (1) holds by open βη on
j = E ∘ p for free X,m,p,Y,g with p:X→D. It fails at free j:X→W.
The returned map is E ∘ read ∘ j.

Here is why these restricted inputs suffice for the same changes.
For any legal z and type B, let pack[z] v[Y] s = s[z] v.
It passes Pack(B) iff v maps some permitted choice at z into B.
For necessity at answer tag ⊥ use the handler returning the pair of
tag and map. Admit exactly ⊥ and pairs of legal tags and maps with
this property. Sufficiency takes a witnessing choice. Consequently
constant maps at ⊥ embed B into Pack(B) with membership reflection.

Use pack at the report tag with the row tests now returning values in L.
Obtain equality and inequality tests there by constant maps into O
using the corresponding private tags. Thus both formula tests take
values in Pack(L). Lift lᵢ into Pack(L) by the constant embedding.
Use pack at e for OR, giving F. Lift F into D by constant functions.
This defines p on the paired records exactly as for j above, with
p ⊥ = ⊥. Now use j = E ∘ p. Membership reflects along E by read.
Finally c[z] m₀ j passes W exactly when p maps some allowed choice
at z into D, by the same recording test with first handler bottom and
second handler ignoring m. Thus both profiles and the common separator
test hold. Here j ⊥ = E ⊥ passes even though it need not be ⊥.
The intermediate domain D cannot have both uniform tests into L.
Otherwise the formula read (j x) ∈ D would give the excluded separator.

## Checks and open step

Run [dispatch.py](../experiments/global-feedback/dispatch.py) with
`python3.12 -B`. The two-value search found no replay among six typed
triples of U,m,n, even restricting equality to typed calls. Each
single answer choice permits replay in the finite test. Rebuilding
from the root alone fails on a free family. The signed comparison and
both choice profiles agree in
256 cases with arbitrary changes of the bits. Replacing OR by conjunction
breaks all 256. In 512 three-by-three relations the 50 rectangles
permit combining the two lists, and 174 relations cover every row
without a common column. Syntax controls test both orders of the pair.
The program checks read and both open branch comparisons.
These calculations do not prove the infinite claims.

The finite control detects all omissions through a single field.
Can any finite T also return **a free map** in (1) while detecting
the same changes? The argument supplies no such extension.
