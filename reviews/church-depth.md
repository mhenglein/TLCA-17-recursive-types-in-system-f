# Review of the fixed Church pair

14 December 2026 · [Issue 108](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108#issuecomment-7716316304) · [Argument](../notes/church-depth.md) · [Checks](../results/church-depth/checks.md)

**Scope.** The positive result concerns singleton entries for one
sequence of observations. The negative result quantifies over all
term-closed decoders for the *specified* constructor. The latter
uses a different input at the same output. It does not follow
from the calculation of the chosen composite alone.

## Definitions and quantifiers

- [Action](../formal/FrontierResearch/ChurchDepth/Action.lean) uses the actual lifted D of C151. Under the F binder the package parameter is lifted once, and under its two further binders the source and target parameters are lifted three times altogether. The nested H(X) in the package handler is unchanged. The checker verifies both closed term types by reduction.
- [Links](../formal/FrontierResearch/ChurchDepth/Transfer.lean) give the singleton entries at their stated observations. A trace in the opposite direction can have other requests paid by the encoder at zero. The proof transports both directions of the tests in this more general case. Typing gives no table uniqueness.
- [The split implication](../formal/FrontierResearch/ChurchDepth/Chain.lean) selects a trace for every input once. It obtains uniqueness from the open split. The proof of the depth tests quantifies over any sequence with traces and uses neither uniqueness nor a split. The first output witnesses the seed and output n+1 witnesses height n. The initial tag is 4. Its successor uses the fresh tag of the previous frame.
- [The explicit outputs](../formal/FrontierResearch/ChurchDepth/Sequence.lean) feed the original token at the previous output to both arms. The transformed fork uses that token's body. The domains of both F and N reverse direction twice, so the event order is correct. The chosen last return is the input, which lets the decoder supply the distinguished request. Counts grow on this sequence. [Injectivity](../formal/FrontierResearch/ChurchDepth/Growth.lean) is of the sequence of outputs indexed by height.
- [The first collision](../formal/FrontierResearch/ChurchDepth/Collision.lean) uses bag membership, so it does not assume that the first element of a multiset can be read. Both original arms have the same child. In particular `notStrict` concerns the chosen output only. The second input needs no trace of its own.

## Checking all alternatives

[The upper bound](../formal/FrontierResearch/ChurchDepth/Post.lean)
starts with *any* entry of the action. Its domain calculation
uses [supply inversion](../formal/FrontierResearch/ChurchDepth/Supply.lean)
on any finite argument bag. No permission to drop or merge equal
requests is used. The two other cases use the same proof for
a term slot and a type slot. The lower bound in Action goes in
the opposite direction and would not imply this bound.

[Extraction](../formal/FrontierResearch/ChurchDepth/Projection.lean)
accounts for both nonempty and empty type demands and for the
handler bag. It does not require that any child was previously
stored. At a singleton input [the outer handler](../formal/FrontierResearch/ChurchDepth/Inspect.lean)
must make one request. The proof uses the exact input count for
each request. The transformed token and child bag are determined
by [the four changes in direction](../formal/FrontierResearch/ChurchDepth/Fixed.lean).
The last return address remains unrestricted.

[The all-output collision](../formal/FrontierResearch/ChurchDepth/Choices.lean)
instantiates the unrestricted result at a fork on a token with
empty type demands. Relocating requests changes the original
child but preserves the totals. The lower bound works at the
same last return. Even the new children need no readback
invariant to give encoder entries. Every trace chain starts with
a nonempty handler bag, and every next output has one too.

[No term-closed decoder](../formal/FrontierResearch/ChurchDepth/Separate.lean)
can invert this encoder on a variable. Its denotation has zero
cost, so one distinguished encoder entry must pay the singleton
from that variable. The second input gives a second possible
price. No assumption that an arbitrary semantic token has a
closed realizer enters this step.

[The final proof](../formal/FrontierResearch/ChurchDepth/Result.lean)
discharges the premise of [Reduce](../formal/FrontierResearch/ChurchDepth/Reduce.lean)
with the action bound and the exact extraction map. For the
full law we use the [C151 specialization](../formal/FrontierResearch/PackageDepth/Equation.lean)
of the [open source computation](../sources/icfp99.md). It provides
the required closed decoder. The proof leaves other constructors
at C and all other representations open.

## Independent checks

A separate read of the six modules at 7127785592fa210052594a64ab269a82f198793a
checked the terms, trace transport, quantifiers and indexing. It
pointed out that injectivity of the sequence did not yet follow.
Growth now proves this additional fact.

The second read of the collision and conditional obstruction at
d91e7a22b76985aeaec3926957821e4b078e405f raised a possible free Q
in `notStrict`. Direct inspection of that commit and the final
source found the explicit function `output` in both positions.
The example for an arbitrary Q in [the audit](../results/church-depth/Audit.lean)
instead applies `everyDecoder` with its trace-chain premise.
The same review confirmed that the unrestricted upper bound was
needed to exclude every decoder.

A separate read at 34c428ccbec41e3447ceb2facfbbb8f2b7f20d1e
checked Supply, Direction, Post and Reduce. In particular the
bound works for arbitrary webs, costs, environments and input
events. The slot calculation and both directions through each
domain were checked against the actual D action. No hidden
typing or closure premise was found in that bound.
