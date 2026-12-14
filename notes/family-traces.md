# Can one program realize a family of traces?

17-RIGID, 14 December 2026. Issue [106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7708895176). Plan from main `4fa7c9940f6b89be36282acfc7905187466924f7`. This investigation concerns a necessary test for the [approved question](../research/problem.md).

## Result

Take the four paths 00, 01, 10 and 11. In the first row change even parity to odd. Keep the other two rows fixed.

| Row | Source paths | Target paths |
| --- | --- | --- |
| Parity | 00, 11 | 01, 10 |
| First bit zero | 00, 01 | 00, 01 |
| Second bit zero | 00, 10 | 00, 10 |

Omit parity and use identity. Omit either other row and flip its bit.
Every pair is realized by a single closed System F program that is its
own open βη inverse. The three sources share 00. The targets have no
common path. **No typed encoder has all three specified table entries.**
[Hierarchy](../formal/FrontierResearch/FamilyTraces/Hierarchy.lean)
proves this at every finite size, allowing tests with repetitions.

For the positive body H of [C100](../research/claims/C100.md), every
open split forces a common positive quantifier path and both signed
paths below it, across arbitrarily many parallel observations.
[The theorem](../formal/FrontierResearch/FamilyTraces/Uniform.lean)
includes identical answers, repeated labels and arbitrary final tokens.

**Counting these paths cannot finish the proof.** One pair of raw
terms with an open inverse uses the very same three paths at all
depths of the Church carrier J. One two-label token exposes a failure
of typing. [C124](../research/claims/C124.md) already excludes all
typed splits at J. [Problem 17](../research/problem.md) remains open.

[Main statements](../formal/FrontierResearch/FamilyTraces/Result.lean) · [Review](../reviews/family-traces.md) · [Checks](../results/family-traces/checks.md)

## Plan before formalization

1. Take one positive body and an arbitrary candidate finite type T. An open left inverse yields a trace for every source token in C117. To rule out that pair it suffices to find a family of those traces incompatible with running the same two programs.
2. Let the index set be any nonempty type, including an infinite type. At a type variable use an arbitrary relation on tuples of tokens. In an arrow demand one member in each coordinate and test every such tuple at the argument type. A single empty bag makes this condition vacuous. At a universal type admit pairs of label sets and relations, with all relations available for the tuple of empty label sets. Check substitution before using the interpretation on a program. In particular account for all unmarked arguments supplied to a decoder, even when some coordinates pick marked arguments and others do not.
3. Look for a uniform position in the target type for every sensitive source position. Try to force unbounded depth by iteration. Check the argument against honest splits, the scope of the policy at empty labels and the possibility of reuse through multiple demands. Record a failure of this route explicitly if the depth argument fails.
4. Test whether binary comparisons suffice. Use a binary tree whose paths encode bit strings. One observation tests parity and the others fix one bit each. Changing parity should be invisible on any proper subfamily, with an actual typed permutation of arguments as witness. Test the full family independently by a predicate on the leaves.
5. Check open conversions, typing and exact resource semantics in Lean. Review the quantifiers against the source. Run the axiom audit, kernel replay, repository checks and clean reproduction. Leave the shared records to the integrator.

## Simultaneous traces

Use the [C117 tables](../formal/FrontierResearch/ExactResources/One.lean).
A web W has a set D of term tokens and L of labels. The two slots
identify D with a bag of term tokens and a result, or a bag of labels
and a result, respectively. A bag is a finite multiset. Write [u]v
for one term request u with result v, and _v for no requests.
Write {k}v for one type request k. Each web can use its own slots.

A trace of e,d at p,q means e has an entry producing q at cost
[p]. The decoder produces p on [q]+l where e can supply l at cost
zero. A typed split gives an injection selecting q for every p.
The same selection works before any particular test is chosen.

Let i range over any small index type. The programs are shared and
the webs Wᵢ may differ. Write P for a relation on tuples of term tokens.
The condition grid(P,l) means P(x) for every tuple x choosing a member
xᵢ of lᵢ at each i. A single empty bag leaves no such tuple.

* At a type variable use its assigned tuple relation.
* At an arrow require the result tuple to pass whenever the grid
  of all argument bags passes at the domain.
* At a universal require its body for each permitted pair K,P
  such that Kᵢ covers every requested label at i. K is a tuple of
  sets of labels. Extend the assignment by P. When all sets are
  empty every P must be permitted.

[Substitution](../formal/FrontierResearch/FamilyTraces/Test.lean)
and [typing](../formal/FrontierResearch/FamilyTraces/Typing.lean)
hold with arbitrary cost monoids at the different coordinates. A
compound type operand supplies no labels. A variable uses its assigned
pair. A lambda can be applied to exactly the members of each demand
bag, with all supplied at zero cost. A type abstraction uses the
chosen label sets themselves.

[Entry and comparison](../formal/FrontierResearch/FamilyTraces/Trace.lean)
work even with open type parameters. Closed term contexts suffice.
For a tuple of traces of the same typed programs e:S→T and d:T→S,
the input tuple passes S iff the output tuple passes T. In the forward
direction each bag is a singleton. In the reverse direction pick
any tuple of decoder requests. If it is the distinguished tuple,
use the hypothesis. Otherwise, use e again. At each coordinate
equal to the distinguished output take the original singleton input.
At every other coordinate take the empty input supplied by the
auxiliary entry. There is at least one such empty bag. The grid is
therefore true, so that tuple passes. This allows repeated requests
and arbitrary mixtures. It proves no independent left inverse for
auxiliary requests.

[Raw comparisons](../formal/FrontierResearch/FamilyTraces/Untyped.lean)
use a nonempty index type. The two relations on tokens and labels
must satisfy the arrow and type slot equivalences of
[C122](../research/claims/C122.md) with grids in place of pairs.
No typing of e,d is needed for this variant. A general typed menu
need not give such an untyped reading.

## Which paths must be shared?

Use

    P(X) = ∀Z.Z→X
    H(T) = ∀A.(∀X.(X→T)→(X→A)→P(X)→A)→A
    J    = ∀Y.(H(Y)→Y)→Y.

Fix e,d splitting H(T) into a closed T. At each coordinate choose
an arbitrary token p. A row contains two labels k,u and two tokens
x,y per coordinate. Above p put the C120 layer

    {k} [ {u} [ _p ] (_(_x)) ] y.

Apply the chosen trace injection at each coordinate. Repeat with
any finite list of rows, each new layer outside the current result.
Each row in the list has the following witness in the final tuple.

1. Follow a common path through the syntax of T to a positive universal.
   At every domain step each coordinate must supply a member of the
   current bag. The members may differ. At the selected universal
   **every** type bag is nonempty and contains only that coordinate's k.
2. Inside this one instance the bound variable occurs on one common
   negative path with tokens x and one common positive path with tokens y.
   Signs reverse on entering a domain.

The proof uses a change of exactly one menu choice. For an outer
relation R with a permitted choice at the inner label, the layer
tests

    (test(T,p) → R(x)) → R(y).

This follows by [unfolding](../formal/FrontierResearch/FamilyTraces/Layer.lean).
For a selected row, put a special label tuple k at the site under
test. Offer all R satisfying R(x) → R(y) at the tuple of singleton
sets for k. In addition, allow the empty relation on any label
sets missing a reserved stop label in a distinguished coordinate.
Allow arbitrary relations on subtuples of those singleton sets
with at least one empty component. No set containing the stop
label in the distinguished coordinate is admitted.

In that coordinate ensure x and y differ and only the selected
row or its repetitions have label k. Other rows then admit only
the empty relation on any sets covering their outer labels.
The inner choices can always use the empty relation.
The terminal token in this coordinate skips all domains and
requests the stop label at every universal on the result path.
Since T is closed this path reaches a universal. Thus the initial
tuple passes. Every layer preserves passing. Now add the single
relation {x} at the singleton label tuple k. It rejects the selected
layer for any child. Every surrounding layer passes rejection
outward by choosing the empty relation. The
[stack proof](../formal/FrontierResearch/FamilyTraces/Stack.lean)
uses trace equivalence at each step.

Follow this change through T. A domain reverses its direction. At
a previously available universal choice follow the body. A newly
available choice can cause rejection only at a positive universal.
If one coordinate has no labels there, remove its singleton set
and keep the others. The relation was then already available. Thus
all coordinates actually request their label. At the selected body,
the old menu succeeds with the empty relation and with {x,y}, and
fails with {x}. The first comparison forces x negatively. The second
forces y positively. See [Site](../formal/FrontierResearch/FamilyTraces/Site.lean)
and [Pin](../formal/FrontierResearch/FamilyTraces/Pin.lean).

[Padding](../formal/FrontierResearch/FamilyTraces/Pad.lean) supplies
the distinguished coordinate using the C120 forest. Use 0 as stop,
1 as the selected label, 2 elsewhere and leaves 0,1 as answers.
Every original coordinate keeps its own arbitrary tokens and labels.
Deleting the extra coordinate from the witnessed paths gives the claim.
The extra trace exists by the split hypothesis at the same programs.
There is no uniform bound on the number of distinct semantic requests
at one syntax path. Repeated equal rows need not have separate witnesses.

## Why no finite size of group suffices

Let I = ∀B.B→B. Put

    U₀ = I→I
    Uₙ₊₁ = (Uₙ→I)→(Uₙ→I)→I.

All are closed and inhabited. At I take the token b with an empty
type demand and no term demand, ending at any chosen seed. Every
nonempty family of these tokens fails. At the empty label tuple
choose the empty relation.

Code a Boolean function on n bits at Uₙ. At a leaf use [b]b for
true and _b for false. At an internal node with children l,r use
a single request [l]b in the first slot, a single request [r]b
in the second and b as result. By induction a family passes iff
one bit string makes all its functions true. At a leaf a single
missing demand makes the implication fail. At a branch the test
is the disjunction of success on the left and on the right.
[Tree.common](../formal/FrontierResearch/FamilyTraces/Tree.lean)
uses arbitrary menus and arbitrary nonempty index sets.

There are n+1 rows. The first accepts even parity on the source
side and odd on the target side. The other n rows each require a
specific bit to be zero on both sides. The sources agree at the
all-zero string. No string works at the targets. The forward
typing theorem alone excludes all the specified entries together.

For any list of at most n rows, including repeated indices, choose
an omitted row. If it is the parity row, use the identity action.
Otherwise flip the omitted bit. At the selected level exchange
the two continuations. At other levels preserve their order.
Under both continuations apply the same transformation to the child.
[Switch](../formal/FrontierResearch/FamilyTraces/Switch.lean)
checks the open inverse by β and η. [Exact](../formal/FrontierResearch/FamilyTraces/Exact.lean)
computes singleton entries with no auxiliary requests.
[Program](../formal/FrontierResearch/FamilyTraces/Program.lean)
relates those entries to the bit flip. The same program pair
works even if each retained row uses a different web and seed.

The family of types varies with n. The result concerns prescribed
pairs of tokens. It gives no obstruction to choosing a different
image for a source token. The first table above is the case n = 2.

## One path can hold all layers

Here is the explicit reason the path count alone fails. Ignore typing
but keep both term and type binders, the raw conversion rules and the
exact table semantics. Write

    D f = λu v. u (f v)
    C f = λu v. f (u v)
    B f = λu. ΛX. f (u[X])
    V h = B (D (B (D (C (B (D (D h)))))))
    e x = ΛX. λh. h (V h x)
    d y = y[I] (λt.t).

Use I on every term binder. Applying each of D,C,B to identity
returns identity by βη. Hence d(e x) converts to x for every
open x. These are raw terms with closed annotations. In particular
a variable annotated I is not a function awaiting a term argument.

The [table proof](../formal/FrontierResearch/FamilyTraces/Copy.lean)
works at every web. Each D collects all requests from the current
term bag. C projects the term result. B projects the type result.
At the end, encountering a token a spends one request [a]a on h.
For the output at p, leave the outer type bag empty, return p and
request [p]p plus the bag computed by V. Call this token store(p).
The decoder supplies all those requests by identity. On a layer
whose child is an earlier stored token, the first five projections
reach that child. B,D,D pick out the previous stored inputs. Thus
the same positive H binder in J works for every row by choosing
the relevant fold request. The two paths below it end at the
handler's answer and the outer answer.
[Reuse](../formal/FrontierResearch/FamilyTraces/Reuse.lean)
checks this even for arbitrary initial tokens.

The storage function is injective. It commutes with every C120
web map, including deletion or duplication of labels. The chosen
output occurs at exactly the input costs. The traces pass the
C117 integer gradings, every C121 raw cost reading and the raw
comparison at every nonempty arity. See
[Links](../formal/FrontierResearch/FamilyTraces/Links.lean) and
[sharp](../formal/FrontierResearch/FamilyTraces/Result.lean).

For a direct typed failure choose distinct k and i, and any z.
Take the child {i} _z and one layer with k for both labels and z
for both answers. The child passes J when only k is enabled with
the empty relation. The layer passes H(J). The stored output has
one request [p]p because the child has none. At the empty type
bag of J choose the empty relation for Y. H(Y) now fails on the
input p to that request, so its implication holds and the required
result of J fails. By [transfer](../formal/FrontierResearch/FamilyTraces/Obstruction.lean)
**no typed encoder H(J)→J can realize even this one entry**.
The broader exclusion at J is the imported C124 theorem.

The next question is whether one can force *all* choices of a closed
subtree to pass through a single requested argument while retaining
the typed relation at the surrounding binder. Individual signed paths
alone lose that relation.
