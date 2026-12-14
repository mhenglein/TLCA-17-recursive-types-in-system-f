# Can the same two programs carry every finite package test?

17-RIGID · 14 December 2026 · [Issue 108](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108#issuecomment-7715588046) · [C151](../research/claims/C151.md) · Base 367243f983145fd9d78825b05d7e5f169290a350

## Result

Give two children one request each. Moving both requests to the
second child changes the input. For the constructor below every
output that accepts the first input also accepts the second.
A decoder cannot tell them apart at any such output.

At the same time this constructor and one fixed typed decoder
have singleton traces in both directions along the entire C151
sequence. Each new input uses the preceding output twice. The
outputs are distinct. Their request counts start at 1, 3, 7, 15.
The same type and the same terms suffice throughout.

[Lean statements](../formal/FrontierResearch/ChurchDepth/Result.lean) · [Review](../reviews/church-depth.md) · [Checks](../results/church-depth/checks.md)

## Plan before implementation

For D(X) = F(N(X)), suppose an open split D(R) ≤ R. Choose
the actual encoder and decoder and one trace for every observation.
Start at the F sample, which ignores N(R). Read it at R, form a new
N(R) fork with that result in each of its two maps, put the F
observation around it, then use the same trace selection again.
This produces every depth required by C151. Can fixed typed programs
already realize this family even if a split is not assumed?

Try R = ∀Y.(D(Y)→Y)→Y with its Church constructor and the decoder
folding with D of the constructor. Check actual typing. The decoder
after the encoder should act like D of the reverse composite on
the inputs. Test the sample first. In the next fork count both
calls and the total inherited demands, checking the exact singleton
requests in both directions. Stop if these add unintended demands,
if the maps do not carry the sample, or if they fail at a later
level. Reuse the [finite tree method](family-prices.md), checking
the changed variance and carrier.

For a positive result prove by induction that the same two closed
programs send every such input to a token at R with the exact
inverse trace. Verify rigidity, the empty result path and all
depth verdicts using those traces on those inputs. Compare to
the analogous requirement on a hypothetical actual split and
isolate the extra use a general impossibility proof would need.
In particular, equality on this family alone gives no equation on
an arbitrary free variable. Recheck the source rule, ask for an
independent read, audit all declarations, replay and reproduce.

## Stronger test before inverting the encoder

The selected sequence has a second input at every fork. A split
could try a different output. Test the [same constructor with any
decoder](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108#issuecomment-7715996123).
There is a free choice of the last return address. Indeed `putAt`
already works at every address. The part that should be determined
is the *rest* of the output.

Invert the action with one event for each child. Charge the original
child itself, then read its type demand and term demand separately
and add these over the finite bag. The child fixes the result of
extracting it. Codomains and binders keep the direction of this
property. Each domain reverses the direction after lifting the
property to bags. Check all four reversals. For the outermost
application, one input should force exactly one argument request.
Stop if an additional demand or another choice survives that calculation.
If it succeeds, vary the input while preserving both totals and keeping
the last return address fixed. Check whether every trace sequence fails
uniqueness, including those with different decoders. This test depends
on the actual encoder syntax. It leaves arbitrary constructors open.

## Terms and types

Use the [fixed body of C151](../research/claims/C151.md). The
letters in these formulas stand for types. The sum of two bags
below retains repeated occurrences.

    P(X) = ∀Z.Z→X
    H(U) = ∀A.(∀B.(B→U)→(B→A)→P(B)→A)→A
    N(U) = ∀Y.(∀X.(X→U)→H(X)→Y)→Y
    F(U) = ∀A.(H(A)→U→A)→A
    D(U) = F(N(U))
    C    = ∀Y.(D(Y)→Y)→Y

All substitutions avoid capture. The free occurrence in D lies
under four arrow domains. [Body.closed](../formal/FrontierResearch/PackageDepth/Body.lean)
relates the lifted body to F(N(U)) when U is closed.

For j from S to T, write N(j) for the map

    λn.ΛY.λg. n[Y] (ΛX.λw h. g[X] (λx.j (w x)) h)

and D(j) for

    λp.ΛA.λu. p[A] (λh n. u h (N(j) n)).

For closed arguments read these formulas with their full type
annotations in [Action](../formal/FrontierResearch/ChurchDepth/Action.lean).
The same formulas under binders lift the types of S and T.
The two maps are the ordinary Church constructor and a fold.

    e : D(C) → C
    e p = ΛY.λf. f (D(λc.c[Y] f) p)

    d : C → D(C)
    d c = c[D(C)] (D(e))

Thus d(e p) reduces to D(e) (D(d) p). Expanding D and N
composes the two maps on the stored X→C. Left inversion on
a free variable would require a further equation. The proof
below does not assume any principle identifying these maps.

## Which part of a split is used?

Use the C117 forest of resource observations. A table entry
`table e q [p]` means the program can supply output q with one
request for p. A trace also supplies a decoder entry for p with
one request for q plus a bag that the encoder can supply without
input. A link has the two singleton entries, with the extra bag
empty. Neither notion requires exclusivity.

Let Q(0) be an output for the sample of C151. Its input ignores
the package and makes the disjointness test on H. For n ≥ 0
the next input wraps a package fork in the F observation
`EmptyPath.N`. The two arms have different labels and both
use Q(n). The first tag is 4. Later tags use the fresh label of
the previous frame. See [Chain](../formal/FrontierResearch/ChurchDepth/Chain.lean).

1. Given a genuine split, fix the trace selection on *all* inputs once. Use it on the sample and recursively on these new inputs. Every selected output q has exactly one possible encoder bill, the singleton of its input. This is [costOnly](../formal/FrontierResearch/ExactResources/One.lean) applied to each trace.
2. To obtain the depth tests, only the typings and traces are needed. The [transfer proof](../formal/FrontierResearch/ChurchDepth/Transfer.lean) sends each verdict forwards through the encoder and backwards through the decoder. Its other requests are paid at zero. It also transports every price test, hence rigidity. The sample gives the initial signal. Each fork raises it one level and the F wrapper preserves the test and forces an empty result path.
3. Thus Q(n+1) has the C151 verdicts at height n, including the empty path and rigidity. Q(0) is the seed. No assumption identifies outputs at distinct heights.

## One pair realizes the traces

Write E(l,b) for a token with an empty outer type demand, term
demand l and return b. Write a⇒b for a term slot requesting
one a and returning b. A child E(l,b) fed to the map c ↦ c[Y] f
returns b and adds exactly l to the demands on f. All observations
in this calculation use finite bags.

The [event relation](../formal/FrontierResearch/ChurchDepth/Action.lean)
describes what D does to these children. A binder retains its
labels. A codomain retains the domain bag. A domain processes
the whole bag and reverses the input and output. Charges add.
For an input p, transformed token z and total inherited requests k,
the [encoder](../formal/FrontierResearch/ChurchDepth/Store.lean)
can supply

    E([z⇒out] + k, out)

for **any** last return out. For the chosen sequence set out = p.
The decoder can pay all these requests. Inductively every child
has a singleton encoder entry and its inherited requests can be
supplied by D(e) at zero. Reversing the events supplies the one
new request z⇒p. This proves the singleton decoder entry as well
as the invariant for the next step.

At the sample z = p and k is empty. At the next fork both
children are the previous output E(l,b), so k = l + l and z
is the same fork on b. [Sequence](../formal/FrontierResearch/ChurchDepth/Sequence.lean)
defines the outputs by recursion, without a fresh choice of
programs or outputs. The [count](../formal/FrontierResearch/ChurchDepth/Growth.lean)
takes m to 1 + 2m, so different heights give different tokens.
C151 now excludes C from every tower whose base embeds in M.

## Why every closed decoder fails for e

The forward calculation alone would allow a decoder to choose
an unexamined output. The following converse has no restriction
to the chosen outputs.

- [Projection](../formal/FrontierResearch/ChurchDepth/Projection.lean) accounts separately for each child's type labels and term requests. The event of the extraction map charges one copy of the original child. Reading the two bags and summing is additive.
- [Supply](../formal/FrontierResearch/ChurchDepth/Supply.lean), [Direction](../formal/FrontierResearch/ChurchDepth/Direction.lean) and [Post](../formal/FrontierResearch/ChurchDepth/Post.lean) invert the action on D. All requests in an applied domain are covered, including zero requests. The same slot calculation treats both term and type application. [Fixed](../formal/FrontierResearch/ChurchDepth/Fixed.lean) proves that each input fixes both the transformed token and the multiset of its children. A domain flips this determination. The four flips restore its original direction.
- [Inspect](../formal/FrontierResearch/ChurchDepth/Inspect.lean) inverts the outer applications. One input forces exactly one transformed request since each transformed request consumes exactly one input. The last return is still free. [allEntries](../formal/FrontierResearch/ChurchDepth/Result.lean) gives this necessary form at every singleton table entry on every web.
- Take the fork with two children E(l,b) for any nonempty l. Replace them by E(0,b) and E(l+l,b). [The inputs differ](../formal/FrontierResearch/ChurchDepth/Collision.lean). The original pair has the same child in each arm, whereas the first changed arm has an empty demand. The transformed return and both total bills are unchanged. [Choices](../formal/FrontierResearch/ChurchDepth/Choices.lean) reapplies the forward calculation at the same last return. Every singleton output entry for the original input accepts the second input too. This happens at every fork of every trace chain with e, since even an alternative sample output has a nonempty request bag.
- [Separate](../formal/FrontierResearch/ChurchDepth/Separate.lean) uses a single such fork. On an input priced by its own singleton, a decoder returning that price must obtain it from one encoder entry. Its other entries cost zero. Swap in the second price at that one entry. This violates equality with the original variable. Term closure of the decoder suffices. Its System F typing is unnecessary.

The [Mendler source rule](../sources/mendler.md) supplies the
algebra with a map into the carrier and a recursive call. For D
the [existing specialization](../formal/FrontierResearch/PackageDepth/Equation.lean)
would give a closed decoder for the constructor in that law.
It therefore rules out every closed typed recursor paired with e.

The two inputs are resource tokens. The proof needs no closed
System F terms denoting them. The equality being refuted is on
a free variable. We used the syntax of e to invert its action.
Another constructor could keep the two bags separate. Can a typed
constructor distinguish every redistribution at every height without
requiring a fresh position in its carrier type?
