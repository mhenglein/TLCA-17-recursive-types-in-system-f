# Can any fixed map preserve the child?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712073102) · Base e61275b61f9d8abf6fb65f89eb80097aa3014624. See [the approved question](../research/problem.md), [C100](../research/claims/C100.md), [C117](../research/claims/C117.md), [C124](../research/claims/C124.md) and [the earlier example](child-requests.md).

## Result

[ChildRequests](child-requests.md) ruled out a specific projection.
**No closed typed map at all** works in its place. For each of the two iterators, Mendler M and Church J, a single
input defeats every such map and every typed decoder. The encoder can still give
each input its own output. At M the previous choice still gives the
iteration law. Here N(S) means [box S](../formal/FrontierResearch/EarlierChoice/Box.lean).
See [Boundary.lost and noLaw, applied at J](../formal/FrontierResearch/EarlierChoice/Target.lean)
and [storage at M](../formal/FrontierResearch/EarlierChoice/Result.lean).
Only M uses the iteration example from ChildRequests.

A second result applies to **any** closed finite carrier for the F
body of [C125](../research/claims/C125.md). It must have a single
observation that detects disjointness of arbitrary sets of bit strings
at an earlier world but passes on the whole later frame for all such
sets. [required](../formal/FrontierResearch/EarlierChoice/Necessary.lean)
derives this for every full F law. The exclusion applies to
carriers satisfying Simple. Both iterators are Simple.
The package N(S) meets the observation condition
for S equal to J or M. Other constructors at N(S) are not excluded
by this work. The general problem remains open.

[Proof review](../reviews/earlier-choice.md) · [Reproduction](../results/earlier-choice/checks.md)

## Route before implementation

Take H from C100, the Mendler iterator M, the Church iterator J and

    N(S) = ∀Y.(∀X.(X→S)→H(X)→Y)→Y
    r : N(S)→S
    e p = ΛY.λh.h[N(S)] r p

Keep r completely arbitrary, closed and typed. Assume the H split at e. On a test of a single child t, C117 requires at least one trace at an output q of the shape in ChildRequests. Every request for r in q with argument bag supported on t has a return at S. If all these returns pass then we should be able to take X containing t, and force q to pass. Seek a single trace obstruction for all r and d. The stronger question is whether any encoder at this carrier can work.

1. Add one world strictly before the star of C124. Allow every persistent predicate with empty labels. At label 1 initially allow only the predicate false here and true from the star onward. At label 2 initially allow only the total predicate. They are both available at the star in every policy of C124. Use only these three initial options. At the star use C124 unchanged. Prove soundness including every compound type substitution, via a pair of a present test and the old star interpretation.
2. At S find a token z testing disjointness at the star root. At M try label 1 for A, one handler with empty X label demand and pass from X to A only at d. Give the handler the H(X) observation from C124. At N(S) ask for 1, and one handler choosing X at 2. Request z from the map on a selected d distinct from y. Ignore the payload. At the star a predicate at 2 accepting only y avoids d so this token should pass for every policy. At the earlier world X must be total. A false early Y requires z to pass there, including at the star. To make early and star acceptance of z agree, choose the observation's first label and its inner guards carefully. Try the H layer with empty labels to read this child exactly.
3. Study the restricted recovery this would force through S. A token passing at the star must still pass at the earlier world on the union of two policy pairs that agree on a countable record. At the constructor output select the finite list of projections supporting the child. Check the condition at later worlds independently. If the same list works for all complementary partitions, use the diagonal of C124.
4. For S = M, each step is a positive closure rule on Y. Its premise involves a choice of X, map tests from X into Y and H(X). For fixed X try to prove the union condition for H(X), including the early world. Retain a witness X for each successful premise in the record. Such predicates have countably many bits. At a world and each subset of the finitely many step returns, intersect persistent Y satisfying closure strictly later and containing the selected returns there. Retain this least assignment and witnesses. Work backwards from the tips. Try to show the least assignment is below any assignment closed on the union with those returns. Test the unrestricted Y case separately from the fixed labels.
5. Check where the argument stops if r is allowed to depend on other data, or if the carrier itself changes. Review semantics independently. Run Lean with declaration audits, clean kernel replay, combined imports, repository checks and clean reproduction. Push only on the claimed personal branches and link to verified work in the issues.

## Final tests and two changes to the plan

Here are the bodies. In the code `T t` denotes H(t). An open split
means d(e p) =βη p for a free p, with both maps closed and typed.

    P(B) = ∀Z.Z→B
    H(U) = ∀A.(∀B.(B→U)→(B→A)→P(B)→A)→A
    F(U) = ∀A.(H(A)→U→A)→A
    J    = ∀A.(H(A)→A)→A
    M    = ∀A.(∀X.(X→A)→H(X)→A)→A

Use the [C124 star](choice-unions.md) of a root and countably many
incomparable tips. For each pair p of sets of infinite bit strings,
keep the whole old interpretation. Add a single predecessor of
the root. A view assigns a set of tokens now and a persistent
predicate on the star. A token passing now must pass at the root.
All predicates persist upwards.

At the predecessor allow any such view at the empty label set.
At {1} allow only L, false now and true on the whole star. At {2}
allow only A, true everywhere. Both star parts are permitted at the
old labels. At arrows and universals require both the old root test
and the usual implication or universal test here. A type argument
that is a variable keeps its labels. Every compound has empty
labels and its actual interpretation is an allowed view.
[Before](../formal/FrontierResearch/EarlierChoice/Before.lean) and
[Typing](../formal/FrontierResearch/EarlierChoice/Typing.lean)
prove substitution and typing. Thus one actual trace with both
programs typed preserves the early test. This uses the decoder row
and passes each extra input by typing the encoder on the empty bag.
A split supplies such a trace for each input, chosen before p.

The final proof uses the same label 1 on both binders of the
[N(S) observation](../formal/FrontierResearch/EarlierChoice/Observe.lean).
The first plan, with 2 inside, also asks S to pass now. Label 1
inside tests precisely its old root answer. This removes the need
for a new proof about the shape of each original S observation.
For the upper bound we replaced the proposed backwards construction
of least assignments with a single countable collection of tests.

### Why one extra stage matters

Write y and d for the two different leaf tokens of C124. At N(S)
use a token t asking for label 1 and one handler with return y.
The handler also asks for label 1 and uses only the map X→S,
on the single argument d and with return z. Its final return is y.

On the star, for any choice of Y, the handler has to work when
X admits just y at every world. This choice is available at 1
since it accepts y at the root. The map test is vacuous. The
handler therefore forces Y on y, exactly what the outer arrow
requires. This works even at the tips. The token passes on the
star regardless of z.

Now the only Y and X at 1 are L. The handler has no obligations
left on the star because Y is true there. The map succeeds just
when z passes S at the star root. There is no earlier requirement
on z because X rejects d now. The two implications ending at the
false answer Y test exactly that success. If z detects disjointness
on the star, t therefore detects disjointness now while always passing
later. [Hidden](../formal/FrontierResearch/EarlierChoice/Hidden.lean)
records both facts. At H(N(S)) one unlabelled handler using only a
map with no arguments and return t reads t exactly. The reverse
direction uses the false early answer with total later predicate at
empty labels.

### Why a projection cannot preserve this test

For a fixed view X, if H(X) passes at one token on policies p and q,
it passes on their componentwise union. At the star this is C124.
Initially the answer choices are the same. A handler that passes on
the union passes on either side. The payload P uses the C124
coverage of simultaneous arguments later and identical options now.
[Join](../formal/FrontierResearch/EarlierChoice/Join.lean) tracks
both directions through the arrow domains.

Say a conclusion U has a certificate at p if a sequence of fixed
views Xᵢ suffices for the following implication. For any q with
the same H(Xᵢ) answers as p at every world and token, U holds on
the union of p and q. The sequence may depend on p. It retains
the views themselves as well as the answers. Countably many
certificates combine by pairing indices. A single view with all
its answers is coded by countably many bits.

If every disjoint pair certified disjointness, record these bits
at each pair (D, complement of D). Equal records for two such pairs
would imply that their union is still disjoint. This is possible
only when their left sets coincide. That would inject all sets of
bit strings into bit strings, contrary to
[the diagonal](../formal/FrontierResearch/EarlierChoice/Diagonal.lean).

For both J and M, if a token passes on the star on every policy,
its early success at p has a certificate. To see this, fix its
finite bag of step requests. For an answer Y the test at the
outer arrow requires Y on the return whenever every step passes.
Let D(r,Y) be a condition implying persistence of Y. At first use
the condition that Y is persistent and that all these steps pass
on policy r. Define a view K at p by putting a token at a world
in K if it is certified that **every** Y satisfying D contains
that token there. K persists, since each Y does. Because worlds
and tokens are countable, there is a single certificate ensuring
K is included in every such Y on the union.
[Core](../formal/FrontierResearch/EarlierChoice/Core.lean) supplies
that certificate without a termination or continuity premise.

Each required step passes at K. For J, when its inputs at H(K)
pass, keep the fixed view K. The union property preserves those
inputs, and positivity gives H(Y) for every Y above K. The step
then supplies the return at Y. That certifies its return at K.
For M, fix the X of a particular use of the step. That choice
remains available on the union. Keep its H(X) answers and use
the common inclusion of K in Y for all map demands from X into K.
This argument handles both the old and new arrow tests. It needs
one X for the implication being checked. It need not record every
possible X simultaneously. See [Fold](../formal/FrontierResearch/EarlierChoice/Fold.lean).

If the outer demand is empty, use K as the answer. The original
success gives the required certificate at the return. If it asks
for L, the fixed answer is false now. Success requires that the
step bag cannot pass at L. To see that this is certified, use
D(r,Y) saying Y = L and all steps pass. If failure of the bag
has no certificate, K equals L. Its star part is total and any
early token in K would certify failure. Yet all steps pass at K,
a contradiction. The always-true answer and unavailable choices
are immediate. [Small](../formal/FrontierResearch/EarlierChoice/Small.lean)
calls this conclusion Simple.

### The same input for every map and decoder

[C124](../research/claims/C124.md) gives z at J. To obtain one at M,
use [an open retraction](../formal/FrontierResearch/EarlierChoice/Retract.lean).

    toM j = ΛA.λg.j[A] (g[A] id)
    toJ m = ΛA.λh.m[A] (ΛX.λf p.h (H(f) p))

The composite on j reduces to j by β and η, including the identity
action on H. Choose one C117 trace of this pair at the C124 input.
It preserves every star test. Form t from z as above, then the H
input reading t. Neither depends on r or on a decoder.

For e in the plan, every table output at this input stores the
input unchanged in the H slot of a single handler. The map slot
has a finite bag of requests to r. The
[table equivalence](../formal/FrontierResearch/EarlierChoice/Entry.lean)
works with any input multiset. It gives a private output for each
singleton even if there is no decoder.

Suppose the output is traced. It passes on the star for all pairs.
Test its handler at the fixed X containing just t, now and later.
The H slot passes by the child test. For any map request whose
arguments are all t, typing r gives a return at S passing on the
star for all pairs. For a disjoint p it also passes now by typing.
By Simple its early success is certified. Other arguments impose
no condition at this X. Combine the certificates. On every matched
union the handler test forces the output to pass, so by decoding
the input passes and the union is disjoint. This contradicts
the diagonal. [Obstruction](../formal/FrontierResearch/EarlierChoice/Obstruction.lean)
even allows the individual requests to come from different typed
programs with the specified domain and codomain. This conclusion
requires the stated output shape.

### Consequences without a constructor restriction

At H(S) the same idea as at N(S) works by ignoring the last two
fields. This makes a [gate](../formal/FrontierResearch/EarlierChoice/Gate.lean)
which always passes later. With the inner label 1 it queries an S
token at the star root. Thus whenever S has a star token detecting
disjointness, an H split at S forces a hidden observation there too.

For F the [C125 sample](../formal/FrontierResearch/NestedChoices/Demand.lean)
already detects disjointness on the star independently of its
recursive argument. [Starter](../formal/FrontierResearch/EarlierChoice/Starter.lean)
proves the same test now. At the only initial answer L the H(L)
input asks for 2, whose current answer is true. At the star the
total predicate at L lets the handler compare at a tip with the
bit opposite the chosen string. The H(L) input therefore passes.
The step asking for it cannot meet the false initial answer.

An F split gives a trace taking this sample to z at S. Now make a
second F observation with answer demand 1 and two handler requests.
The first ignores H and asks for z. The second ignores S and asks
for the gate at H(Y) with inner label 2. On the star that gate
always passes, so the second request forces the outer answer.
Initially it fails for Y = L because X is total even now. That
leaves the first request to read z.
[Required](../formal/FrontierResearch/EarlierChoice/Necessary.lean)
uses the **same** encoder and decoder for both traces, starting
from the C125 full open law. Consequently no Simple carrier works
for F. Two layers of F already have the hidden observation with
no assumed programs. This is a necessary condition.

**Next question.** Can a carrier use the same internal copy of the
star test every time another earlier stage is required? A positive
answer for the tests alone would still leave the open conversion
to prove.
