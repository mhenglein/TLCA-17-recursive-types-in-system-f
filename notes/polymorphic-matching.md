# Joint projection growth

**Correction to 5e0d79c.** One fixed finite System F carrier supports
both open projections and the stronger Boolean reader. The growth
theorem holds there. See [the concrete witness](#one-fixed-carrier).

13 December 2026. Issue #60. Route: derive a binary observation tree in
the existing filter model from the two open equations. Test singleton
leaves against complements, then iterate to obtain private incomparable
tokens at a single shared input. Compare finite matching and look for
countermodels to any proposed upper bound.

## Assumptions and result

Base d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022.
[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) points to
[21](https://tlca.di.unito.it/opltlca/problem21.pdf). Use explicit F with
both kinds of β and η, finite T in n type parameters, no extra term
parameters. The conditional reduction in [issue 60](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/60)
at [3854e58](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3854e58/notes/boolean-pairing.md)
uses the full open recursion equation for F X = B→X, B = ∀A.A→A→A.
At result F T, the algebra ΛX.λup.λrec.λh.λb.up(h b) gives a closed
decoder D with D(C f) = f for open f. Thus take

    p(x,y) = C (λb:B.b[T] x y)
    L z = D z true                 R z = D z false.

We require only L(p(x,y)) = x and R(p(x,y)) = y in the same open
context. Abstract x,y for the requested P. Conversely apply P to those
variables for the open body. In Lean x has index 1, y index 0. The
path bit false means go left (the Church true sample). The bottom map
T→∀A.A from full recursion is unused. We make no reduction from the
separate ∀B.B→X test.

**Ordinary proof.** Let W₀ contain the empty word and Wₖ₊₁ = {0,1} × Wₖ.
For a table f on Wₖ with values x,y, build a leaf at zero and otherwise
apply P to the trees of the two restrictions. Apply the projections
from the first letter to the last. Open substitution cancels the root
and induction returns f(w). All terms type at T in the same context.
Distinct tables disagree at some w, so conversion would identify x,y,
impossible by erasure and Model.distinct. Exactly 2^(2^k) classes occur
among these tables, including two at zero. The words themselves give
distinct tests. No decoder or constructor changes with k.

## A fixed pair must copy every observation

[Paths.lean](../formal/FrontierResearch/PolymorphicMatching/Paths.lean)
uses the [filter model](../formal/FrontierResearch/Model.lean) of erased
terms. A point is a set of tokens closed under entailment. J(X,Y) is
the meaning of p at x=X,y=Y. Erasure soundness permits arbitrary
points, including ones without typed representatives. By read, membership
of a in X is equivalent to J(X,Y) containing all tokens of some finite
list accepted by L for output a. Closedness of L removes dependence
on the two inputs. Similarly for R.

Fix a and the left branch. Compare

    low  = (all consequences of a, empty)
    high = (all tokens that do not entail a, full).

Both coordinates are closed under entailment by transitivity. The test
succeeds at low. Pick a witnessing list. It fails at high so some u
on that list is missing there. Whenever X contains a, low lies below
(X,Y). Otherwise (X,Y) lies below high. Monotonicity gives

    u ∈ J(X,Y)  iff  a ∈ X

for **all** X,Y. The whole list need not reduce to u outside the image.
The symmetric proof works on the right. This argument needs a greatest
negative input. Arbitrary models with a disjunctive observation need
not have one.

Choose these two token transformations once (privateToken, tag).
Compose outermost first as functions, so the last letter acts on a
first. Then exactPath reads a at leaf w by one token path(w,a).
If path(w,a) entails path(v,c) at equal depths, put all consequences
of a at w and empty elsewhere. Closure gives w=v and a entails c
(reflect). Thus even at one common all-full tree there are 2^k
pairwise incomparable required tokens for any one a. More generally
each finite input antichain of size m forces width at least m·2^k.
In particular no fixed finite set up to mutual entailment can supply
these tags. No preservation of entailment or computable choice is asserted.

tables checks injectivity for full/empty leaves. For the ordinary syntax
bridge, interpret x as full and y as empty. At an internal node use
the erasure of λx.λy.p applied to both subtrees. Twice applying betaSem
with closed arguments evaluates the body with y then x pushed onto the
environment. The older tail is irrelevant because p is bounded by two
(induct on syntax, increasing the bound under lambda). This identifies
the semantic trees above. Lean checks this
syntax induction (bridge), typing given well-formed T (typed), and
conversion implies table equality (separate). The count is ordinary arithmetic.

## A cut bound even with different simple typings

Here is a conditional bridge to simple matching. Erase types and use a
different variable z_w at every leaf. Suppose for each w we can type
the erased projection context around this same tree in the simply typed
calculus with all leaves assigned the same simple A. Allow a different
simple type S_w at the tree root in each derivation. Assume each composite
βη-normalizes to z_w (as required by the open laws via erasure and
confluence). Its result type is A by subject reduction. Give every atom
two elements and arrows full function sets. For each distinct S the tree
has just one denotation in this environment at S, even with different
internal typings. Indeed reduce to its common β-normal form. At a fixed
type lambdas have forced domains and a variable head forces all argument
types. Induction gives uniqueness, and reduction preserves denotation.

For the words assigned S, fix other leaves. Each selected coordinate
factors through that single denotation by its typed context, which is
closed apart from the hole. Hence

    |S| ≥ |A|^(number of words assigned S)
    sum over distinct S of floor(log base |A| of |S|) ≥ 2^k.

This rules out even a finite menu of cut types at fixed A across all
depths. A single S=A already fails at depth one. The argument also
applies to any subset of paths with such derivations. It does not infer
these derivations from F. For example the F identity at ∀X.X→X may
be applied to itself, and λi:(∀X.X→X).i[∀X.X→X] i erases to untypable
self-application. Even simple erasures can change types at each use.

## Attempts to break the bound

There is a sharp reason to retain the cut hypothesis. Use the same raw
P = λx y k.k x y, L = λz.z (λx y.x), R = λz.z (λx y.y) forever.
Starting at S₀=A, set Sᵢ₊₁=(Sᵢ→Sᵢ→Sᵢ)→Sᵢ. Each level types with
P:Sᵢ→Sᵢ→Sᵢ₊₁ and projections Sᵢ₊₁→Sᵢ. All path tests work.
These untyped maps also pass the filter test: the proof uses only
bounded variables and the erased equations. Thus fixed erased code
and even simple typability at every finite depth cannot contradict
growth. This example changes carrier. [C028](../research/claims/C028.md)
instead fixes an iterator receiving each layer with layer-dependent
maps. Neither supplies a repeated split at one interface.
[C031](../research/claims/C031.md) constrains an instance in full
recursion, and [C045](../research/claims/C045.md) excludes its stated
safe selector class there. Neither premise follows from the weak equations.

I checked the following files in the #21 checkout at
9c669e4befd32f73447825a4d79365f118aa8363 under formal/. Their problems
use simple types. At a given simple interface one can test projections
jointly by abstracting the leaves and passing all outputs, in word order,
to a fresh bound collector of type A→...→A→o. The target passes the
corresponding leaf variables. Congruence gives one direction. In the
other, equality of long normal forms at rigid collector head forces
argument equality. Share each program unknown only at a common type.
Splitting it into different typed unknowns loses the shared-code constraint.
This encoding is ordinary reasoning, with no claim of fragment membership.

* Histogram.lean, simultaneous, selects a least trimmed solution for
  one solvable problem and all FreeSpare prices. It does not bound our
  given programs. The collector target itself grows with the word count.
* Windows.lean, covers and decision, need Within or a uniform witness
  for solvable problems. No such bound follows from this encoding.
* CellDecision.lean, solve_iff, needs shells. A terminal right side
  suffices by leaf_decision. The collector is applied to arguments.
* OpenFactor.lean, match_iff, requires accepts with an atomic input
  and a separate final factor. Independent factors do not enforce
  repeated L,R. ProjectExamples.lean, missed, includes both a solvable
  and an unsolvable case with no verdict at budget three.

## One fixed carrier

13 December 2026, follow-up to #60. The question left open in the first
version has a positive witness from [#62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/notes/finite-specialisation.md).
That work supplies C and D. Here we apply the shared path theorem and
show that one repeated token map already has an infinite antichain orbit.
The earlier simple-type bound still applies under its stated assumptions.

Write Bool = ∀Z.Z→Z→Z. Take exactly the Boolean variant (flag false).

    Q A = ∀B.(B→A)→(A→B)→B→Bool→A
    T   = ∀A.(Q A→A)→A
    C : (Bool→T)→T                  D : T→Bool→T
    P = λx:T.λy:T.C (λb:Bool.b[T] x y)
    L = λt:T.D t true               R = λt:T.D t false

The two selectors are ΛZ.λu:Z.λv:Z.u and ΛZ.λu:Z.λv:Z.v.
By #62 recovery, D(C f) converts to f for a fresh variable f.
Substitute the open function above. The remaining reductions are
ordinary Church selection. Crucially C consumes the *whole* function.
Two samples still cannot distinguish λb.x from λb.b[T] x x.

To see why fixed typing works, let W r = (r→r→r)→r. In D at result
parameter r the argument t is used at W r. The handler constructs a
pair of results at r. In the main reduction the first projection selects
one result and the second projection inside the continuation selects
the other. Both split the diagonal. Transport through Q therefore
cancels on the open package by βη. See the linked #62 calculation.
At the head of a nested projection on a neutral t the successive
outer type requests are r, W r, W(W r), and so on, one W per decoder
on the way in. This describes the main demand, not every internal
call or a lower bound on every reduction strategy. Every projected
value still has type T. A finite table of simple instances misses this
ability to instantiate the same outer universal repeatedly.

[Fixed.lean](../results/polymorphic-matching/Fixed.lean) checks this
specialisation against #62. openReader substitutes into recovery.
project and witness check the two open equations. programs checks the
three closed typings. growth checks typing and table separation for
arbitrary depth. No variable for a program remains in these theorems.
The names true and false for Church values are independent of the
reader flag and path bits.

## An infinite antichain from one map

[Orbit.lean](../formal/FrontierResearch/PolymorphicMatching/Orbit.lean)
proves a stronger consequence than increasing finite widths. Fix a
token a and either branch b. Write U for its tag transformation and V
for the other one. Put u₀ = V(a) and uᵢ₊₁ = U(uᵢ).
If uᵢ entails uⱼ, peel off common U steps by depth-one reflection.
With unequal indices we would have an entailment between a V output
and a U output in one direction, impossible by the same reflection.
Thus i=j. Fixed.infinite applies this at the displayed T without any
pairing hypothesis. The tags are existentially chosen model observations,
not System F terms or claims about the number of type instances per tag.

For example take b left. The words R, LR, LLR, ... access independent
slots. Put the next slot on the right and the rest on the left of a
pair. End the finite chain with x. The first m words recover the m
slots by cancellation, yielding 2^m distinct open terms with m nodes.
This last count is ordinary reasoning. No infinite System F term is used.

**Boundary.** Fixed F typing cannot forbid this growth. This particular
T is inhabited: at A,h apply h to ΛB.λf.λg.λb.λs.f b with the indicated
domains. It cannot map to ∀A.A by normalization. The dummy-free variant
belongs to the separate BooleanPairing work. [C045](../research/claims/C045.md)
excludes the full open recursion law here, as checked by
[noRecursor](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/formal/FrontierResearch/FiniteSpecialisation/Separation.lean).
The missing constraint is the arbitrary step with the recursive call
itself. Can that extra equation force a restriction outside C045?
This is not resolved by the reader or path tests.

## Full recursion rules out positive occurrences of the final variable

13 December 2026. [Issue 66](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/66).
Base 9812d90f6604792fa15152925aa73c0679ef54d7.
[Descent.lean](../formal/FrontierResearch/PolymorphicMatching/Descent.lean)
uses the recursive argument to strengthen the earlier growth test. The
plan is to follow diagonal pairs from bottom, rule out a passing upper
bound by descent, then find types admitting the union of all stages.
Token counts alone gave no obstruction at #62.

### Statement

Follow arrow results and universal bodies in a finite closed T to its
last variable A. Locate its binder ∀A.U on this path. Require every
occurrence of this bound A in U to be positive, counting arrow domains
from U. Variables bound by other binders are unrestricted. No condition
on any earlier domain, detached closed component, or negative binder
is needed. This is quiet in the code. In de Bruijn notation ends
increments the target index under each intervening universal.

For either F X = Bool→X or F X = ∀Z.Z→X there are no closed programs

    c : F T → T
    r : ∀Y.(∀X.(X→T)→(X→Y)→F X→Y)→T→Y

with the open βη equation, for fresh Y, g and p,

    r[Y] g (c p) = g[T] id_T (r[Y] g) p.

Theorems noRule and noQuantified use Algebra.Law and the actual
constructor and recursor types at these two bodies. Quantification is
over every program pair, including impredicative type applications.
The proof uses the recursive argument. It does not need to inspect
the map back into T, so it does not separate recursion from iteration.

### Strictly outside the C045 hypotheses

    T = ∀A.(∀X.(X→X)→(∀Y.Y→X)→A→X)→A

The inner A crosses two domains. The X binder occurs negatively and
its first domain X→X has a negative X. Thus it fails C045 safety.
The positive Y binder returns X. The theorem outside checks closedness,
quiet and failure of Diagonal.check. Replacing ∀Y.Y→X by any finite
type independent of A in scope preserves the two polarity checks and
gives infinitely many examples. This criterion complements C045.
For example ∀A.(A→A)→A has mixed final A and meets C045.

The example is not excluded just by lack of programs at the requested
types. Take O = ∀Z.Z. For t:T obtain O by t[O] applied to
ΛX.λf:X→X.λk:(∀Y.Y→X).λa:O.a[X]. Therefore a recursor of the right
type may ignore g and eliminate O into Y. A constructor can select
true, or instantiate at Bool and supply true. These typings alone
impose no open computation. This control is ordinary reasoning.

### A constraint on both token maps

Use [Tags](../formal/FrontierResearch/Tags/Typing.lean), with codes,
allTags and initial assignment. Values are token sets closed under
entailment. Passing T means satisfying its unary predicate. This
model retains a type argument as an extra input. Do not identify
its maps with the earlier erasure-model maps.

Write C for the value of c. Since we start in the all-bottom type
environment the carrier tag is bottom. Define

    pack(x,y) = λb.b ⊥ x y
    J(x,y) = C(pack(x,y))
    d₀ = ⊥,    dᵢ₊₁ = J(dᵢ,dᵢ).

Here lambdas denote semantic abstraction. Every dᵢ passes T by
constructor typing and the Boolean test at tag zero (admitted).
The stages increase by monotonicity.

For either bit b let x_b denote the selected coordinate. The model
admits maps U_b with

    U_b(a) ∈ J(x₀,x₁)  iff  a ∈ x_b

for all closed inputs and every token a. In compute substitute a
closed semantic step in the raw open equation. For projectPair use
a step returning p applied to the chosen Boolean. Its typing is
unnecessary for raw soundness. The same finite witness and greatest
negative input argument as before gives embeddings, this time for J.

The full rule gives more. By Interaction.live, C ⊥ contains a token a.
For **any** such a, **every** exact pair of maps, and **every** word w,

    U_w(a) ∈ dᵢ  iff  length(w) < i.

The empty word first appears at stage one since ⊥ is empty and C is
monotone. Each additional letter shifts first appearance by one step.
See seed, copies and birth. In particular a longer path token cannot
entail a shorter one. This conclusion concerns tokens starting in
C ⊥. It need not hold for arbitrary seeds.

### Why the union cannot pass

The key extra obstruction is about whole stages. The token timing
identity alone does not establish it. Adapt [C019](../research/claims/C019.md)
to the Boolean reader with the constant first selector. Use a semantic
step that ignores the abstract type and map back to T, and returns
a marked node with every child equal to k(p true), where k is the
recursive argument. The accessible-tree candidate from Height contains
bottom. The step passes because true passes Bool, so p true passes
the abstract candidate and k returns an accessible tree.

Let H be r applied at tag zero to that step. By the equation H(C p)
is a marked node with child H(p true). By typing H maps passing
closed inputs to accessible trees. Consequently any passing closed
x admits well-founded descent by the relation

    v below x  iff  ∃ closed p, C p ⊆ x and v ⊆ p true.

Monotonicity transfers a step to the marked tree. The proof uses
the subvalue-closed tree edge, so it needs no typing of p itself.
See accessible, expose and descent.

Let d be the union of the dᵢ. It is closed under entailment. Each
token of J(d,d) depends on finitely many tokens of d, all present
at one stage. Thus J(d,d) ⊆ d. If a passing closed x contained
every dᵢ, take p = pack(d,d). Then d is below x and below itself.
This contradicts accessibility (noBound). In particular no single
passing value contains every stage. This argument does not say
that containing just the path tokens suffices for a contradiction.

### Why the stated carriers admit the union

For each fixed argument u, applying a union of functions to u gives
the union of the results. The witness for application uses one
function token. This direction needs no directedness. Follow the
result path, fixing each passing argument, tag and candidate. At
the binder of A, first choose the smallest candidate {⊥} with the
same tag. Along the remaining result path each passing stage must
then return ⊥. The union also returns ⊥. Thus the union passes
the entire body at the smallest candidate (withTiny). Positivity
in A now enlarges that candidate to any required candidate (vary).
This proves unionPass even for an arbitrary countable family.

Apply unionPass to the diagonal stages to contradict noBound.
For the quantified reader apply the same union theorem directly to
Height.obstruction, which uses constant predecessors. This is a
carrier exclusion for both reader operators. It neither rules out
all mixed final binders nor invalidates #62's reader retractions.

**Next gap.** For a mixed final binder, a function argument may
preserve a larger candidate while moving bottom outside {⊥}. The
smallest-candidate transfer fails. Can a weaker closure condition
admit just the diagonal stages on a mixed carrier with an unsafe
binder? No unrestricted #17 conclusion follows.
