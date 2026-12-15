# What can counting hidden functions detect?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7718443605) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d9cbf2af793bb80f54c89cad70e6e9f5d9c9ac38)

## Route before implementation

The [one-map equation](global-one-map.md) would let a decoder recover a
map from a fresh two-point domain. Distinct maps must have distinct
encodings. Try to bound these maps at
all closed finite types. First try to break the test in the structural
graph model of [C100](carrier-amplification.md#which-choices-can-change).
Give each fresh label an independent domain of any available size.
At ordinary labels allow all predicates. Seek one fixed finite type and
one pair of graphs passing the typings and equation simultaneously.
Store a label and a reader separately using [the reader split](finite-specialisation.md).
Test recovery on open fields. At ordinary labels try forcing bottom by
applying an input of type O = ∀Z.Z to the code O. Test the same construction
with two predicates at the very same fresh label. A raw graph that
inspects label codes still needs a System F implementation.

## Result and scope

One fixed finite type passes this test. Its interpretation may have
infinitely many elements. One pair of **semantic graphs** works for
all these policies, legal hidden labels and closed graph arguments j,s,
including ill-typed ones. This refutes an obstruction based only on those tests.
This graph test alone cannot settle [equation (1)](global-one-map.md).
The [later fixed-answer argument](global-one-map.md#one-fixed-answer-already-suffices-for-exclusion)
uses recovery of a free handler in System F.

An empty input does not force every output to ⊥. In [graph application](../formal/FrontierResearch/Tags/Meaning.lean)
the empty demand list [fits](../formal/FrontierResearch/Model.lean) ⊥,
so applying the total graph to ⊥ gives the total graph. Even the typed
encoder at T=∀R.R→R can ignore j and return the polymorphic identity.
The bottom test in the construction concerns only o[O].

Use the [structural model](arbitrary-carrier.md#interpretation-and-assumptions).
A candidate contains bottom (⊥). Arrow domains test closed graphs only.
At a universal, supply the code of a closed type b and test every candidate
in its menu W(b). Pick once and for all a set F of selector labels wide for
the finite System F helpers below. F may be infinite. For each policy,

* each b in F has an empty menu or one arbitrary candidate,
* every other label, including O, allows all candidates.

Each singleton menu can change independently. The graph programs do
not inspect candidates or change with the policy.

## A label and one reader

Use the following closed System F types and operations. Variables bound
inside a type are fresh for its parameters. Write f⋆p[Z] z o = f (p[Z] z o).

    O = ∀Z.Z                     L = ∀Y.(∀X.Y)→Y
    tag X = ΛY.λk.k[X]           R A = ∀Z.Z→O→A
    K A = ∀X.R A→A               Q A = ∀B.(B→A)→(A→B)→B→K A→A
    T = ∀A.(Q A→A)→A

For f:B→A, g:A→B and w:Q B define

    M(f,g,w)[D] u v a k =
        f (w[D] (g ∘ u) (v ∘ f) a (ΛX.λp.g (k[X] (f⋆p)))).

For p:R T set

    E[X] p[A] h = h (ΛB.λf g a k.k[X] (a₀⋆p))
    where a₀ t = f (t[B] (λw.g (h (M(f,g,w))))).

For t:T take V r = (r→r→r)→r with pair a b = λd.d a b, projections
π,ρ and δ duplicating into a pair. Define

    root t = t[L] (λu.u[L] id id (tag O) (ΛX.λp.tag X))
    read t[Z] z o[r] k = π (t[V r] h)
    h u = pair (π (u[r] δ ρ (t[r] k) (ΛX.λp.p[Z] z o)))
               (k (M(π,δ,u))).

Thus root (E[X] p) = tag X. The first projection in read selects
the original (p[Z] z o)[r] with handler λw.k (M(π,δ,M(δ,ρ,w))).
Since πδ = ρδ = id, both changes of argument cancel, including the
callback at K. Both η rules give the original w and then the whole
reader p. These are open System F conversions. The [operand bound](carrier-amplification.md#which-choices-can-change)
gives semantic typing of E, root and read for these policies.

## Raw dispatch

Write b for its code. For b in F set p(b,j)[b] x o = j x. Otherwise
set p(b,j)[b] x o = j (o[O]). At every other legal label z ≠ b the
reader returns ⊥. With const(x) the constant graph function returning x,

    back(b,p) x = p[b] x ⊥                if b ∈ F
                  p[b] ⊥ (const(x))       otherwise
    c[b] j = E[b] p(b,j)
    d t[Y] s = root t[Y] (Λb.s[b] (back(b,read t))).

For each legal i include its branch of p only if both input labels
contain its key. Include its branch of back if the input label contains
its key. For every i outside F this uses its own positive key. Take
unions of the outputs. These preserve closure under entailment. For
each output token choose one witnessing i. Its one or two key tests
and the support of the selected applications give finite support by
the finite union of these finite lists. Thus [graph abstraction](../formal/FrontierResearch/Tags/Meaning.lean)
applies even for infinite F. At actual codes exactly the intended
branch fires. In either case back(b,p(b,j)) = j by graph η. The two
open conversions give d (c[b] j) [Y] s = s[b] j for all legal b.

For c take Q in W(b) and j mapping its closed members into T. At a
private b the only reader test there uses Q, so it passes. Elsewhere
every passing o:O has o[O] = ⊥ by the bottom-only choice at O. Thus
j (o[O]) passes since ⊥ belongs to Q. Using j o directly would be
unsound. [Some nonempty graphs pass O](menu-diagonal.md#follow-up-control-proposed-in-review).

For d take any passing t, answer predicate Y and passing s. The argument
to root t[Y] must pass ∀X.Y. For each Q in W(b) the obligation is just
Y(s[b] (back(b,read t))). Since Y is independent of X, we may apply
the premise on s[b] at **any** R in W(b). In F use R = Q and the
reader test. Outside F take R = {⊥} even when Q is larger. Then
const(⊥) = ⊥ passes O. This argument never says back sends all of Q
into T at ordinary b. An empty menu requires no check.

## Two ways to break the construction

1. At a single private b admit both the bottom-only and total candidates.
   Identity maps the former into T. But the reader at b must handle
   greatest under the latter. It returns greatest, which [fails T](../formal/FrontierResearch/Diagonal/Policy.lean)
   by testing every binder at O with the bottom-only choice and using
   bottom at all arrows. If c[b] id passed, read would recover this
   failing reader, a contradiction.
2. Allow the hidden type variable in the raw equation to have the
   empty graph as tag. No key fires, so the map returned is ⊥. A raw
   handler returning its map separates this from any nonempty j.
   A System F conversion respects [arbitrary closed tag assignments](../formal/FrontierResearch/Diagonal/Sound.lean).
   The dispatch operations have no such justification.

Run `python3.12 -B experiments/global-feedback/maps.py`. It checks the
closed helpers and open conversions including a wrong-selector control.
A separate three-point enumeration checks the domain conditions and
arbitrary decoder rows. It finds 236 mismatches among 1,836 encoder
cases, all with multiple private choices. This count models only the
interface. The proof above handles the graph operations.

## A necessary test at every carrier

Switch to the [numerical tags](tag-test.md#a-model-with-type-arguments).
Now ⊥ is a legal tag, used for all compound operands. Give it all
candidates. Let each other tag have an independent menu. This is the
[typing argument](../formal/FrontierResearch/Tags/Typing.lean) with
the candidate quantifier restricted to the menu. A variable instantiation
uses its assigned choice. A compound uses its interpreted predicate at
⊥. Both substitution proofs are unchanged. Conversion still holds on
arbitrary closed arguments. Order graphs by inclusion. In this model
[application](../formal/FrontierResearch/Tags/Meaning.lean) is monotone
in both inputs. An arrow token and its finite list of requirements
still witness the output after either input grows. This applies to
tag arguments too.

Now take **any** closed T,c,d satisfying (1). Let J be the closed graphs
passing T. Say a family is compatible if one member of J contains all
its elements. The elements need not pass.
Fix a nonzero tag b. Give it exactly the choices Q(S) consisting of ⊥ and the
[distinct points](../formal/FrontierResearch/Tags/Witness.lean) xᵢ for
i in S, for S in any nonempty family M of subsets of ℕ.
Use the following fixed operations, independent of the menus.

    B(b)   = c[b] ⊥
    Aᵢ(v)  = c[⊥] (λx.if x contains key i then v else ⊥)

Write Q ⇒ J for maps taking closed members of Q into J. Typing gives

    for every tag z and every Q allowed at z,
        for every closed f in Q ⇒ J,  c[z] f ∈ J.

Thus B(b) passes by any choice at b. For Aᵢ(v) take just Q = {⊥}
among all the choices at ⊥. The map sends ⊥ to ⊥ even for v outside J.
All Aᵢ(v) together have a passing upper bound by using c[⊥] with the
map returning greatest on any key and ⊥ otherwise, at the same Q.
For arbitrary sets Vᵢ of closed graphs, even empty, we claim

    {B(b)} ∪ {Aᵢ(v) | i ∈ ℕ, v ∈ Vᵢ} is compatible
      iff some S in M has every Vᵢ compatible for i in S.        (3)

For sufficiency choose a passing upper bound yᵢ for each required set.
Elsewhere use greatest. Put j x = union of yᵢ over keys present in x.
One key suffices for each token. Each xᵢ has only its own key, so
j xᵢ = yᵢ, and j ⊥ = ⊥. This gives j in Q(S) ⇒ J. No closure of J
under unions is needed on other inputs. Since j dominates each
single-key map and ⊥ ≤ b, monotonicity gives the bound c[b] j.

Conversely run d on a passing upper bound with answer tag ⊥ and
handler s[z] f = λk.k z f. As answer predicate allow ⊥ and exactly
these pairs at legal z where f maps some permitted candidate into J.
Every allowed argument of s therefore yields an allowed answer.
By monotonicity and (1) the result dominates (b,⊥) and every
(⊥,single-key map). Apply the result to λx y.x. It gives at least b,
so the result is a pair and its label must be b by the private key.
Applying it to λx y.y gives one f above all the maps. For its one
chosen S, f xᵢ is the required bound of Vᵢ at every i in S.

Nothing requires a Vᵢ to be a singleton. Thus (3) composes on arbitrary
finite trees using the same operations. At each node choose a permitted
set of children and require all of them. To encode a child, apply Aᵢ
to **each** graph of its set separately. Even if a leaf is greatest,
every graph at a parent passes. The question is joint compatibility.

### Try to break (3)

Use I = ∀R.(∀X.(X→R)→R)→R and its ordinary iterator constructor

    c₀[B] j[R] k = k[B] (λx.(j x)[R] k).

At b allow the alternatives {0}, {1}. At two other private labels
u₀,u₁ allow only the bottom-only predicate. Let zᵢ return greatest
at uᵢ and ⊥ elsewhere, ignoring k. No passing upper bound exists at I
by testing uᵢ with bottom k. Yet the left side for Vᵢ = {zᵢ}, i = 0,1
passes with the bound c₀[b] j where j sends xᵢ to zᵢ by key dispatch.
For each answer R,Y and passing k, we have Y(k[b] f) whenever
f ∈ Q({i}) ⇒ Y, for either i. Choose i with R ≠ uᵢ. The actual f
sends both ⊥ and xᵢ to ⊥. The premise applies even if k inspects
the other point. Thus the bound passes directly at I without j
mapping either choice into I. Monotonicity gives domination of all
three graphs.
This is the [different-answer escape](iterator-section.md#a-different-choice-for-each-answer)
with separate data. It refutes (3) for that constructor only.

The same script also enumerates 30,720 finite comparisons for (3).
On subsets of two keys it computes allowed upper records by enumerating
all monotone maps. It compares them with direct checks for upper bounds
of the two input families. For the iterator it checks every
binary-valued handler on the three input bits at b. These are finite
checks of the order and quantifier arguments only.

**Gap.** Can any finite T carry these operations on arbitrary sets?
A proposed bound on incompatible families must account for the
arbitrary answer predicates allowed at ⊥.
