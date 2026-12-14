# All finite H levels at a carrier with no open split

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7707407445) · Base `ef4da4209127ea85e256b8159a4dc740ce148946`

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
