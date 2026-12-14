# Can different layers pay for one another?

17-RIGID, 14 December 2026. [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7709961310). Base `7512f60ea7caa787e821fcef10830bc0084e903e` with [FamilyTraces](family-traces.md) on main 4fa7c99. The [approved question](../research/problem.md) requires the full open computation.

## Result

Give each of two children one identical request. Then give both
requests to one child. A typed Church constructor can accept both
inputs for the very same output. Its decoder reads back the first
input. [Collision](../formal/FrontierResearch/FamilyPrices/Collision.lean)
gives this example on every C117 web with a chosen token.

For the H of [C100](../research/claims/C100.md), **any** open split
forces arbitrarily many distinct shared values at one fixed universal
in the syntax of its carrier. This already holds when every layer uses
the same answer and empty type demands. The number grows across finite
observations. It need never be infinite in any one observation.

The very same typed Church programs meet the depth test and preserve
the new comparisons on the whole class of trees built from previously
stored children. Thus this kind of growth is possible at a finite type.
One particular external child from [C124](../research/claims/C124.md)
prevents even a single trace there. The argument leaves general
carriers open.

[Statements](../formal/FrontierResearch/FamilyPrices/Result.lean) · [Review](../reviews/family-prices.md) · [Checks](../results/family-prices/checks.md)

## Route before formalization

1. Use one distinguished C117 resource web V and an arbitrary family of other webs, possibly empty. Use an arbitrary commutative monoid R of costs. At a variable allow a relation P(a, x, r) on one distinguished token, one tuple of the other tokens and one cost in R. At an arrow supply the distinguished input bag at cost u. Each occurrence a must be paid a single cost c that works for every way x of picking one token from each other input bag. Require the result at the old price plus u. Test every such supply. At a universal offer a priced label permission on V, one plain label permission in each of the other webs and a relation P. Admit every P when all permissions are empty. Use the whole permitted family in a type abstraction. Check unrestricted substitution.
2. Check a family of actual traces of one pair of programs in both directions. In particular test a single auxiliary element in one coordinate of the decoder. If it is in V, the distinguished empty input costs only zero. If it is elsewhere, a singleton distinguished input should be admissible at every cost. Verify the two real recovery examples. Derive the consequence of the full H rule at arbitrary finite carriers.
3. At W(S) = ∀A.(S→A)→A focus on an empty outer demand and a single distinguished request. For a fixed price, try to force a single tuple of matching requests which pays for all choices of arguments at once, using arbitrary P to separate different prices. Test repeated inputs and nonmatching returns.
4. Compare sequences of H layers through the same split, possibly stopping at different depths. Can the price of one site depend on a layer at a different depth? Try explicit mixed tariffs, varying the second family's permissions without changing unary prices. Seek a contradiction for all finite T. Try to falsify any bound on common positions with a compressed test. Independently test whether the family of plain comparisons plus all separate price tests already suffices.
5. Check the formal statements against actual programs and against the source. Record limitations and falsifications. Review independently. Audit the declarations, run fresh replay, repository checks and clean reproduction. Other agents retain the shared files.

## Counting repeated tokens at one quantifier

Here is a more precise route before the counting proof. Use one unpriced partner, with all term tokens colored in two colors. Give the pair one private assignment covering all labels at zero and charging the term pair according to the partner's color. The compulsory arbitrary relations at empty permissions remain available. In the forest give the handler the same zero-colored answer at every stage, the outside answer a fresh name and the base a zero-colored name. Compare a stack with itself. Varying the colors of the fresh names should realize every integer from zero to the height, with one fixed pair of tokens.

In the unpriced token of the target, inspect each individual universal with an empty type demand. Count how many distinct tokens of its own variable occur with both signs in this invocation. I will try to prove that no fixed bound k can work at all invocations. Under such a bound represent every unpriced token by one of finitely many functions of the priced token. At arrows ignore repetitions on the unpriced side, retaining the set of functions for the arguments. At a guarded binder the two private colors suffice. When both sides are unguarded, the unrestricted assignment may be minimized independently for every token seen on just one sign, leaving at most k names plus the two constant choices. Check antitonicity at every domain. If this succeeds, test the same argument when many distinct names may fall into the same class after relabeling. Do not infer unbounded syntax depth from unbounded memory within an invocation.

## An attempted counterexample to the depth obstruction

Take the Church type J = ∀Y.(H(Y)→Y)→Y of C124. Try the ordinary Church constructor e p = ΛY.λh.h (H(λx.x[Y] h) p) and d q = q[H(J)] (H(e)). The composite on a variable would apply H to e after d, so do not assume an inverse. Test what happens on finite observations. For a request p at H(J), replace each previously stored child with its output address, giving p′. Store one new fold request [p′]p and every inherited request. Let the final output token at J be p. Test both program tables on these precise entries. If they work then the price comparison for traces will already apply, even at arbitrary arity and arbitrary menu. Check that all finite layers really are included. A failure on a different child is essential.

## What the open rule would give

Use the positive body and open law from C100.

    P(B) = ∀Z.Z→B
    H(U) = ∀A.(∀B.(B→U)→(B→A)→P(B)→A)→A
    e : H(T) → T
    R : ∀Y.(∀X.(X→T)→(X→Y)→H(X)→Y)→T→Y
    R[Y] g (e p) =βη g[T] id (R[Y] g) p

T is an arbitrary closed finite System F type. Both programs are
closed. The equation is in the free variables Y, g and p. The
[existing specialization](../formal/FrontierResearch/CarrierAmplification/Full.lean)
takes Y = H(T) and maps the first field of H through the supplied map
into T. It produces a closed d with d (e p) =βη p.

A C117 web has tokens at term and type slots. Decomposing a term
slot gives a finite multiset of argument tokens and one result token.
At a type slot the multiset contains type labels. Write [x]y for a
term slot with singleton argument and return y. A trace p ↦ q has an
encoder entry at q with input [p]. A decoder entry at p asks for [q]
plus a multiset of auxiliary tokens the encoder supplies with empty
input. An open split gives such traces for every p. It also forces
[uniqueness](../formal/FrontierResearch/ExactResources/One.lean) of
the input multiset at any such q. A trace alone lacks that last property.

### Pricing a simultaneous test

Take the menu in the plan. For each member of the distinguished bag,
its price must work against the whole product of choices in the other
bags. Sum these prices in the given commutative monoid. For every
possible sum u, the result must pass at price r+u. An empty partner
bag makes the product empty. If there are no partner coordinates, the
product instead has the unique empty tuple.

At type application a variable uses its assigned permission. Every
compound type has empty label permissions and its own relation.
[Typing](../formal/FrontierResearch/FamilyPrices/Typing.lean)
handles substitution of arbitrary such types. At term abstraction
it offers exactly the allowed prices against all the partner bags.
At type abstraction it offers the labels of the chosen permission.

[Compare](../formal/FrontierResearch/FamilyPrices/Trace.lean) uses
actual table entries of a single typed pair of programs. Forward,
supply the marked tuple. Backward, distinguish three cases.

* The marked tuple already passes.
* With a different token at a partner, supply that partner's encoder
  output on empty input. This leaves no input tuple to check, so the
  distinguished singleton can use its original price.
* Each auxiliary request in the distinguished bag costs zero.
  Its encoder entry uses the empty multiset. This works against
  every partner tuple, including mixtures with auxiliary entries.

Thus [invariant](../formal/FrontierResearch/FamilyPrices/Result.lean)
gives a single family of injections, before choosing the index type,
webs, menus or prices. Both recovery packages satisfy it at their own
bodies. At ∀A.(S→A)→A with empty type demands,
[needed](../formal/FrontierResearch/FamilyPrices/Continuation.lean)
uses the relation of attainable returns as A. One tuple of requests
must return the outside addresses and supply the distinguished
argument bag against **all** partner choices at price r. For a single
distinguished request this is also sufficient. The tuple may depend
on the test and price.

### Two rows that pass every plain comparison

Set I = ∀X.X→X, B = I→I. Test at B→B→I. Write G for an empty
type demand followed by [z]z. Put b₁ = [G]G and b₀ = []G, making G
separately with the indicated seed z for each row.

| Seed z | Input | Output | One real program |
| --- | --- | --- | --- |
| []a | [b₁][b₀]G | [b₁][b₀]G | Identity |
| [b]b | [b₀][b₁]G | [b₁][b₀]G | Exchange arguments |

The [two programs](../formal/FrontierResearch/FamilyPrices/Swap.lean)
are closed open βη involutions. Hence each row separately respects
the unary tests. The outputs stay distinct even after transport by
C120 web maps. [Plain](../formal/FrontierResearch/FamilyPrices/Separation.lean)
simultaneous tests from FamilyTraces hold on both sides at every
arity, with any repetitions. The raw comparison holds for nonempty
families. In the first slot of the two inputs, the distinguished b₁
faces b₀. Its argument would have to return G at a fixed price for
every possible cost, which is impossible. The outer implication then
holds at any price. With both slots aligned on output only zero
works. Price 1 excludes any common typed encoder for the two prescribed
entries. Changing those outputs can evade this example.

## Recovering the exact comparison of depths

Use one partner. Let the special permission allow all type labels
for free. At its bound variable charge the pair (a,b) exactly c(a,b).
Keep the mandatory arbitrary relations at empty label permissions.
Hence the [special test](../formal/FrontierResearch/FamilyPrices/Pair.lean)
is always required. The arbitrary relations also apply precisely
when both type demands are empty.

A level starts with a traced H observation that asks for no handler.
To add a level, ask for one handler. This handler asks for the first
map once with empty input and returns the preceding T token there.
There are no requests to the other map or the payload. The outside
answer y and handler answer x can be arbitrary at every step. The
distinguished level has nonempty type demands at every H and handler
binder visited. The partner level has no such restriction.

For zero c the following table describes the entire comparison,
including the terminal cases.

| Distinguished depth | Partner depth | Admissible prices |
| --- | --- | --- |
| 0 | Any | 0 |
| Positive | 0 | None |
| n+1 | m+1 | Same as at n,m |

When the distinguished level stops, it needs only its own return.
If the partner stops first, every price would be possible for a
distinguished handler against an empty grid. No fixed answer can pay
all of them. When both proceed, two arrow domains reverse direction
twice. The only possibilities at the child are zero alone and no
price, so [the two reversals](../formal/FrontierResearch/FamilyPrices/Order.lean)
give back the child test. With nonzero tariffs and a unique child
price r, the new price is r+c(y,y′)−c(x,x′) for two guarded layers.

[Order](../formal/FrontierResearch/FamilyPrices/Depth.lean) follows
by transporting along the actual traces. The only price is zero
when n ≤ m. Otherwise there is no price. For counting we require just
the typings and one distinguished level of each depth in the forest.
This weaker hypothesis is called Covered.

### Counting within one invocation

Look at one universal in the partner observation with an empty type
demand. Count the distinct values of **its own bound variable** seen
with both signs in this one invocation. Follow every argument in a
term multiset with reversed sign and the result with unchanged sign.
Cross nested type binders by shifting the variable. Repetitions of a
value do not increase the count. Apply the bound k separately at
every such invocation, at either polarity, including inside arguments.

With this bound the entire behavior of a partner against all
distinguished inputs belongs to one finite list, for the fixed menu
with c(a,b) a two-color function of b. Its length depends only on k
and the type. [Profiles](../formal/FrontierResearch/FamilyPrices/Profiles.lean)
and [Bound](../formal/FrontierResearch/FamilyPrices/Bound.lean)
construct the list recursively.

1. Variables use k named values and two constant cases.
2. An arrow remembers just a subset of the argument list and one
   result behavior. Partner multiplicity does not affect the grid.
3. At a universal remember whether the partner type demand is empty.
   The special permission needs only the two colors. For the
   unrestricted assignment retain arbitrary prices for the k names.
   Use the empty relation on values seen only positively and the full
   relation on values seen only negatively. These choices are hardest
   to satisfy. [Monotonicity](../formal/FrontierResearch/FamilyPrices/Visits.lean)
   and [names](../formal/FrontierResearch/FamilyPrices/Names.lean)
   justify both implications even inside nested domains.

With all colors zero a bounded partner at depth m therefore gives
one function on distinguished forest probes. The function recognizes
exactly the initial segment through m. Since there is a probe at
every depth, it determines m uniquely. Thus the number of possible
exceptional depths is at most the list length. The exceptional
list itself may depend on the programs and need not be computable.

[Eventually](../formal/FrontierResearch/FamilyPrices/Exceptions.lean)
applies uniformly over all partner webs, labels, answers and trace
choices. Above some depth **each** such output exceeds k at one
invocation. [Position](../formal/FrontierResearch/FamilyPrices/Path.lean)
then fixes one syntax path along any sequence of these outputs,
one per depth. For each k, at some depth at least k, this same path
has a witness exceeding k. Argument choices along the path may vary.
The path may depend on the sequence.

A separate [numeric cutoff](../formal/FrontierResearch/FamilyPrices/Count.lean)
works for the named C118 iteration, which starts at a T token.
Mark just the nonzero even names up through 2i.
[Tally](../formal/FrontierResearch/FamilyPrices/Stacks.lean)
reads exactly min(i,n) on height n. One fixed pair thus realizes
n+1 different singleton prices by varying the coloring. For n at
least the list length this refutes the bound directly.

## Why the argument stops

For J = ∀Y.(H(Y)→Y)→Y take the closed programs in the plan.
[Action](../formal/FrontierResearch/FamilyPrices/Action.lean)
checks their typing. For each first-map occurrence let its child
already be a stored token with empty type demand, fold multiset L
and final address b. Replace the child by b. Write z for the resulting
layer and K for the sum of all the L. Store p at J as

    empty type demand, fold multiset {[z]p} + K, address p.

[Put](../formal/FrontierResearch/FamilyPrices/Put.lean) checks this
entry by opening each child on the current fold.
[Mirror](../formal/FrontierResearch/FamilyPrices/Mirror.lean) reverses
the map over H. The decoder supplies the new fold request using
the child encodings, and each inherited request using its earlier
derivation at zero. [Tree](../formal/FrontierResearch/FamilyPrices/Tree.lean)
uses the least class closed under this rule. A layer with no children
starts it. [Build](../formal/FrontierResearch/FamilyPrices/Build.lean)
allows arbitrary finite multiplicities and first-map arguments.
The only condition on the layer is that each child belongs to this
class. No claim about all definable System F terms is needed.

[Control](../formal/FrontierResearch/FamilyPrices/Control.lean) fixes
one injection before any menu. Its result address recovers p. At
inputs outside the class the function just uses a section of the
result projection, with no trace assertion. Inside, one actual
trace exists for the chosen output and all the simultaneous price
tests agree. This includes every repeated level used in the depth
argument. Even at J the unbounded sharing conclusion holds.

For the two-child example take a leaf s with empty type demand and
empty handler bag. Each stored leaf returns s and asks for [s]s.
After redistribution both still return s. The layer z and total K
are unchanged. The encoder table allows the final address to remain
p. The child with no request is outside the generated class since
every stored tree asks at least once. Thus **one** traced output has
a second encoder input. This violates the uniqueness a split would
require. It does not imply the second input also has a trace there,
or that every choice of output for the first input collides.

Independently, [Boundary](../formal/FrontierResearch/FamilyPrices/Boundary.lean)
shows that at the C124 input with a specified external child, **no**
pair of typed programs at J has even one trace. The two table
directions suffice for the transfer in C124, including any auxiliary
requests. The contradiction there compares disjointness of sets of
bit strings with observations restricted on the result path. The
universal exclusion at J is due to C124.

**Next question.** When a layer has many independent children, does
uniqueness of the input multiset force the encoder to keep their
requests separate even at a binder carrying unboundedly many shared
values?
