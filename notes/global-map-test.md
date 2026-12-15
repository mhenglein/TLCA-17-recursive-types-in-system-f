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
infinitely many elements. One pair of **semantic graphs** works for all the indicated policies,
all legal hidden labels, and all closed graph arguments j,s, including
ill-typed ones. This refutes an obstruction based only on those tests.
It leaves open [equation (1)](global-one-map.md) in System F.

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

For arbitrary graph tags implement dispatch by taking the union of
the branches whose positive code keys are present. For p require the
same key on both labels. Unions preserve closure under entailment.
Each output token needs one branch with its key checks and finitely
many witnesses for the applications. Thus [graph abstraction](../formal/FrontierResearch/Tags/Meaning.lean)
applies even for infinite F. At actual codes exactly the intended
branch fires. In either case back(b,p(b,j)) = j by graph η. The two
open conversions give d (c[b] j) [Y] s = s[b] j for all legal b.

For c take Q in W(b) and j mapping its closed members into T. At a
private b the only reader test there uses Q, so it passes. Elsewhere
every passing o:O has o[O] = ⊥ by the bottom-only choice at O. Thus
j (o[O]) passes since ⊥ belongs to Q. Using j o directly would be
unsound. [Some nonempty graphs pass O](menu-diagonal.md#follow-up-control-proposed-in-review).

For d take any passing t. Use root t at L. Its argument must pass
at every b with a permitted choice. If b is private, read t ensures
back sends that choice into T. Otherwise use the bottom-only choice
for s at b. Here const(⊥) = ⊥ passes O. This proves typing even on
values outside the image. An empty menu requires no check at b.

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

**Next test.** Can the equation at the empty tag force a common part
of every typed encoding large enough to contradict the independent
choices at legal tags? Counting the permitted inputs alone misses it.
