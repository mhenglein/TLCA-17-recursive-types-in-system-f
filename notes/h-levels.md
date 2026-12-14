# All finite H levels at a carrier with no open split

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7707407445) · Base `ef4da4209127ea85e256b8159a4dc740ce148946`

## Result

One value of the standard Mendler iterator type M can store any
nonempty finite list of open terms, even at different depths.
For example, put x : O and y : H(H(O)) in the same context. One
M term stores both. The first projection followed by the depth 0
decoder returns x. The second followed by the depth 2 decoder
returns y. Both equations are βη conversions on the open variables.

This works at a type where [every H split fails](iterator-h.md).
Even jointly, finitely many levels cannot store an arbitrary M.
In the graph model, E is injective. A **single** graph passing H(M)
under the unrestricted policy defeats every closed typed decoder
of E. Conversely, one cyclic graph decodes correctly but fails M.

A second encoder on this **same M** has the full pattern of failures
required of a split by this test. It identifies two distinct graphs
passing H(M). Thus this test alone cannot decide the problem.

[Lean results](../formal/FrontierResearch/HLevels/Result.lean) · [Review](../reviews/h-levels.md) · [Checks](../results/h-levels/checks.md)

The general question in [Problem 17](../research/problem.md) remains
open. The restriction on arbitrary carriers below is necessary.
We verify its failure at the specific constructor E at M.

## Route before formalization

Use P(X) = ∀D.D→X and H(X) = ∀A.(∀Z.(Z→X)→(Z→A)→P(Z)→A)→A.
Let M be the [previous iterator carrier](iterator-h.md) and use
the actual constructor E = wrap and iterator of C109.
[C104](../research/claims/C104.md) has a separate leaf constructor
and recovers arbitrary finite layers and mixtures at its own carrier.
Can this happen at M even though every pair fails the open split?

A first plan stored both an M and an H(M) in the fold state, as in
C028. Try a smaller state consisting just of H(M). The other component
is obtained by applying E. Use

    D m = m[H(M)] (ΛX.λf z.H(E ∘ f) z)
    L   = E ∘ D.

Check D(E t) = H(L)t on an arbitrary open input. For a seed take
O = ∀Z.Z. The direct map y ↦ ΛA.λk.y[A] risks losing the variable
when L instantiates it at H(M). Instead use

    B₀ y = E (ΛA.λk.y[A]).

The constant payload is unchanged under H(L). After D, apply it
at A to a handler returning r(p[I] id). This should recover y itself
by type η. Inductively let Bₙ₊₁ = E ∘ H(Bₙ) and decode with D followed
by the lifted previous decoder. Check the inverse and that L fixes
the image simultaneously, including n = 0. Use the same D and E at
every level and identify exactly where the final decoder depends on n.

Test a free variable and mixtures of levels. Rule out a global
retraction with any programs using the previous exclusion. A reverse
embedding of M into even one level would lift to H(M) by the action
and the next embedding, contradicting that same exclusion. Test
whether a single closed choice of inputs stable under L could still
cover M. Check imports, open conversions, scope, readback and replay.

## Refinement before the semantic tests

The pair state is useful after all. Require rebuilding to send bottom
to bottom, so that the same proof covers mixed inputs and their directed
limits. The smaller proposal rebuilds bottom as E applied to bottom,
which the iterator can distinguish from bottom. Keep the pair.
The open terms through the strictness corollary have compiled.

Look for a sharper obstruction than a collision. On arbitrary closed
graphs the constructor E has a raw decoder that returns the last
argument of the step. Test if **one** fixed input passing H(M) with
all choices allowed defeats every closed typed decoder for E.

At each answer A use the request with hidden argument the selector
of width one greater than A. Its first map sends two different markers
to two graphs which miss M at just one answer each. At bottom it gives
bottom. The remaining inputs are bottom. With unrestricted predicates
the hidden argument can use the bottom-only predicate. For any proposed
decoder choose A sufficiently wide, and at its next selector require
one of the two markers. The new H test should fail using a recording
handler at A. At each answer of M the iterator may still choose the
other branch. Then even if the observation of the proposed decoder
is correct at A alone, typing yields a contradiction. Keep the input
independent of A and of the decoder. Test whether failure occurs at
every sufficiently wide answer. Check separately what is true of
all finite mixtures and their limits, and what was only proposed.

## A mixed open test

Use H's continuation twice inside one payload. The first call offers a
left child and its second map makes the second call with a right child.
Terminate the second map of that call with an O input. Fold at a pair
of M's so that the two children are read independently. Check that
lifting rebuilding over the payload only rebuilds the two children.

If this works, arbitrarily many open inputs at **different** levels
can be stored in one M by iterating the binary construction. Use an
O term computed from a child at each join. State the result on an
ordinary context of open variables, with no η law for a Church
product. Test whether this simultaneous recovery also extends to
a copy of M itself inside any such context.

In the graph countertest each pair of markers now also indexes a
number of leading arrows. A tagged failure preceded by that many
constant functions works for every closed carrier, using one map
independent of the carrier. Check the exact scope of the condition
on arbitrary encoders separately from its failure for wrap.

## Test membership at a directed limit

A tree closed under directed unions admits least fixed points of
continuous graph operations preserving it. Use one node that always
replies with its predecessor. Check if every finite stage passes M
but their limit fails M even while the decoder still works. Try a
Mendler step that reads one child at bottom, uses the recursion map
and puts one node back. Select exactly the finite approximants as
the candidate for the result. A fixed point of adding a node cannot
be a finite approximant if the node is injective and always nonempty.
This test separates graph recovery from membership in the type.

## Open equations

Write O = ∀Z.Z and E = wrap. Use the types H and M above. In the
[fold](../formal/FrontierResearch/HLevels/Fold.lean), take the
Church pair S of M and H(M). The same functions L and D are used
at every depth.

    view m = m[S] (ΛX.λf z. let v = H(first ∘ f) z in pair (E v) v)
    L      = first ∘ view
    D      = second ∘ view
    D(E t) = H(L)t
    L(E t) = E(H(L)t)

H(f) acts by composing f with the first map sent to a handler.
The let is notation for substitution. Only the two pair projections
are used. The [levels](../formal/FrontierResearch/HLevels/Levels.lean)
start with B₀ y = E (ΛA.λk.y[A]). The proposed O seed works because
the handler is ignored. Lifted action does not change that payload.
After D, use the handler from the plan and type η.

For n ≥ 0, set Bₙ₊₁ = E ∘ H(Bₙ) and Qₙ₊₁ = H(Qₙ) ∘ D, with Q₀
as above. Functoriality and the two displayed equations give by induction

    Qₙ (Bₙ x)       = x
    L (Bₙ x)        = Bₙ x
    D (E (H(Bₙ) t)) = H(Bₙ) t.

Here x : Hⁿ(O) and t : Hⁿ⁺¹(O). Only Qₙ depends on the depth when
reading back all the way to x. D alone recovers the whole lifted payload.

### Mixed depths

The [join](../formal/FrontierResearch/HLevels/Join.lean) of two M terms
x and y uses two calls in one payload. Use I = ∀Z.Z→Z. For a handler
s at answer A, write

    offer s u v = s[I] (λ_.u) (λ_.v) (ΛB.λ_.id)
    two x y z   = ΛA.λs. offer s x (offer s y (z[A])).

Here z : O. Set z = toEmpty y using the closed M→O program from
[IteratorH](../formal/FrontierResearch/IteratorH/Control.lean).
Applying H(L) to two x y z yields two (L x) (L y) z.
Consequently E (two x y z) is fixed by L if both children are.
D then returns the payload. Read it at the pair of M's, using
the handler sending j, r, p to the pair

    (j w, first (r w))    with w = p[I] id.

The first and second projections yield x and y. The terminal value
is discarded. No η for a Church product enters either equation.

[Family.together](../formal/FrontierResearch/HLevels/Family.lean)
uses a right-associated list of such joins. Entries are Bₙ x. A final
unused position repeats any one stored value, so the list must be
nonempty. A fixed number of right projections, one left and Qₙ recover
each entry. Its decoder depends only on the index and the entry's
depth. The terms may use a common term context with no free type
variables. There is no claim about representing a neutral Church list.

### Why no finite number suffices for the reverse

Suppose closed typed f,g : M→M gave g(L(f x)) = x on a variable.
Then H(f) followed by E and D followed by H(g) would split H(M)
into M, since D ∘ E acts by H(L). This contradicts the
[earlier exclusion](iterator-h.md). See
[noFactor](../formal/FrontierResearch/HLevels/Boundary.lean).

More generally, allow any finite list of open terms vᵢ : H^(nᵢ)(O)
in context x : M and any closed curried decoder consuming these
types to M. If the decoder returned x on those terms, store them
jointly in f x. Use B₀ (toEmpty x) to fill the unused position,
also for an empty list. Build g by feeding the projections to
the decoder. Since L fixes the storage, this contradicts noFactor.
This is Family.noTuple. It makes no comparison between two
distinct finite levels.

## A single input against all decoders

The [raw term](../formal/FrontierResearch/HLevels/Raw.lean)

    λm:M. m[H(M)] (ΛX.λf z.z)

recovers t from E t by β reduction. The step would need to return
H(M) given H(X). The open exclusion forbids this typing. Raw
soundness proves injectivity on all closed graphs. The collision
in [C104](../research/claims/C104.md) therefore cannot work here.

In the [structural model](../formal/FrontierResearch/Diagonal/Policy.lean)
a policy lists permitted predicates at each closed type label. Every
predicate contains bottom. Full allows all such predicates. A graph can
pass full without being the denotation of a typed term.

Use the selector Lₖ = ∀Z.Z→⋯→Z with k arguments. Thus L₀ = O, L₁ = I.
Write w(t) for the number of arrows on the path through results and
universal bodies and b(t) = the selector of index w(t)+1. Let n count only
the initial arrows of N, stopping at its first universal. A closed N
must reach such a universal. The [map j](../formal/FrontierResearch/HLevels/Question.lean)
is fixed once for all N. At bottom it gives bottom. On the two markers
of widths 2n and 2n+1, j returns n constant abstractions followed by
a graph failing at O and I respectively. The latter graph responds at
its one label with the point generated by the ground token and at all
other type codes with bottom. At that label allow the bottom-only
predicate. The ground point still returns itself on all closed arguments,
so it fails every remaining type in the initial environment.

Use **one graph** q. At the code of t and any closed s it returns

    q[t] s = s[b(t)] j ⊥ ⊥.

Full admits q at H(X) for every interpretation of X. The hidden
candidate can contain bottom alone. The first map preserves bottom,
and both remaining inputs are bottom.

For any closed answer t of width at least one, modify just the
choices at b(t). Permit exactly the two predicates containing bottom
and one of the two markers for n. Under this policy the answer at t
can exclude the exact record (b(t), j, ⊥, ⊥). The recording handler
then passes. A legal call producing that record would have to send one
of the two markers through j into N, which the previous test forbids.
But q produces precisely the excluded record.

The [literal test](../formal/FrontierResearch/HLevels/Counter.lean)
uses the rigidity of b(t). A compound type expression instantiating
to b(t) must already be b(t). A variable instantiation is handled by
the agreement of its assigned predicate with the policy. Thus, for
a closed decoder d : N→H(N) with no literal instantiation at b(t),
every passing input gives a passing output. Already its observation
at t under the recording handler must differ from q's. A closed
decoder has only finitely many literal instantiations. The open
[context variant](../formal/FrontierResearch/HLevels/Result.lean)
requires all free term arguments to pass their assigned types in this
specific policy and uses the indicated initial type assignment.

For any hypothetical split e,d at N, the **same** e q must therefore
pass full at N and fail every one of these separate tests whose literal
is missing from d. No size bound on e is needed. This implication has
no special hypothesis on closed N. The syntax bound concerns literal
type arguments in d, including under binders.

At M, n = 0. The graph E q passes each such test. At any outer answer,
use the branch whose failure is at a different label. The payload passes each
[C109 local test](../formal/FrontierResearch/LimitChoices/Iteration.lean)
omitting its bad label, and the two branches together cover all answers.
This proves failure for every typed d on E q at every legal t of positive
width at least the largest literal width in d. Each test is a separate
policy. The graph q itself is outside the denotations of closed typed
terms of H(N), by the same fresh-label test. Its use here is legitimate
because open conversion implies graph equality at every closed assignment.

## Mixed graphs and limits

A [tree](../formal/FrontierResearch/HLevels/Mixed.lean) may be bottom,
a closed graph stored at any level, E applied to a request whose first
map sends every closed input into the trees, or the union of any
nonempty directed family of trees. Directed means that two members
always have a common upper member under inclusion. Finite supports
of graph application lie in single stages. Hence rebuilding commutes
with these unions. Every tree is closed and fixed by L. For such a
request s[b] j ⊥ p, D recovers the hidden tag b, the map j, the bottom
second map and the payload p unchanged. Under the fresh-label
hypotheses of C100 the precise
predicate-choice test therefore applies to these requests.

[Least fixed points](../formal/FrontierResearch/HLevels/Limit.lean)
of finitary graph operations preserving trees are trees. In particular
take node x to be E applied to the request with hidden I, constant
first map returning x, and bottom in the remaining fields. The union
of its iterates from bottom is a nonempty loop. D recovers its request.
On the other hand E applied even to bottom is nonempty. Thus the
simpler rebuilding E ∘ D proposed at the start would lose strictness.

[Membership](../formal/FrontierResearch/HLevels/Membership.lean)
fails at this loop, although each finite approximation passes full
at M. A node is injective by raw recovery and the recording handler,
and always nonempty. The candidate of precisely the finite approximants
therefore has no fixed point of node. A legal step reads a child by
applying the first map to bottom. It applies the given recursive
function to that child, then adds a node. On the loop this would be
a fixed point in the candidate, a contradiction.

In the other direction E q passes full at M. If L fixed it, the fold
equation and raw injectivity would give D(E q) = q. Hence E q lies
outside the trees. These are graph facts. No divergent term is used.

## Falsification plan for arbitrary encoders

Try to satisfy every required failure in Experiment.necessary on the
same M using a different encoder, even though M has no H split.
Take δ m = ΛA.m[A] (ΛX.λf z.z[A] (ΛZ.λj r p.f (j (p[I] id)))).
On B₀ y this should reduce to y by type η. Put E′ = B₁ ∘ H(δ)
and D′ = H(B₀) ∘ Q₁. Thus E′ D′ E′ should recover E′ on a variable,
and D′ E′ D′ should recover D′. Since Q₁ should have literal width
at most one, passing E′ q would imply passing H(δ) q at H(O).
But δ still fails separately at both bad labels of the two markers.
Finally compare q with D′ (E′ q). Its first map sends bottom to an
actual B₀ value, always nonempty. Check both sides under full and
each modified policy. A collision on two such values would refute
sufficiency at the very same M.

### Counterexample to sufficiency

The [second pair](../formal/FrontierResearch/HLevels/Control.lean)
works as planned. Its outer step takes f : X→A and z : H(X).
The inner step takes j : Z→X, r : Z→A and p : P(Z). Thus the
inner step returns f (j (p[I] id)) : A. The outer step returns
z[A] applied to the inner step, and δ m has type O. Consequently

    δ ∘ B₀ = id
    Q₁ ∘ B₁ = id
    D′ ∘ E′ = H(B₀) ∘ H(δ)
    E′ ∘ D′ ∘ E′ = E′
    D′ ∘ E′ ∘ D′ = D′.

These are open term equations. The final two only express recovery
on the respective images.

To check the [graph action](../formal/FrontierResearch/HLevels/Action.lean),
compare q with q′ = D′ (E′ q). Both request the same hidden b(t)
at every answer t. The new first map sends bottom to a value in
the image of E, which is always nonempty. The original sends bottom
to bottom. The exact recording step distinguishes q and q′, but
E′ identifies them. Both inputs and their common output pass full.

[The collision proof](../formal/FrontierResearch/HLevels/Collision.lean)
also checks every modified policy above. If E′ q passed, Q₁ would
send it to H(δ) q passing at H(O). On a bad marker the first map
of the latter gives δ applied to a tagged failure. At the matching
answer label δ gets the ground point and applies it to a closed
handler. This still gives the ground point. Neither marker works
for O. The exact recording step therefore refutes membership.
The common output fails. Since E′ is also typed under each modified
policy, both inputs fail there too. The literal widths of Q₁, E′
and D′ are all at most one. This covers every positive width of t.

| Graph | Full policy | Each of the modified policies |
| --- | --- | --- |
| q and q′ at H(M) | pass | fail |
| E q at M | pass | pass |
| E′ q = E′ q′ at M | pass | fail |

The [comparison](../formal/FrontierResearch/HLevels/Result.lean)
changes only the encoder in the last two rows. Passing like E q
precludes a typed decoder. Failing like E′ q leaves a collision
possible. The example makes no iterator-law claim for E′.

## Next question

Can the literal test be made to retain the whole first map through
both programs, even if the encoder can test each marker separately?
The answer must distinguish genuine recovery from projection through
a smaller type. The two controls above separate the two requirements.
