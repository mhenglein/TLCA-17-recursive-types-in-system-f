# TLCA 17 · Recorded execution to traces

15 December 2026 · 17-AV · [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744735772) · [Original question](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8d16281293f59523da3f0012b9b4bb73c59ddb6a)

**Conditional draft.** [Inputs and one-command check](../experiments/trace-replay-117/README.md) · [Review repairs](../experiments/trace-replay-117/Review.md) · [Missing input](../experiments/trace-replay-117/cert/Bridge.md). No general exclusion has been certified.

## What would suffice

For any well-scoped closed finite S, use only the recorded traversal for U = Z(S) and V = S. It is enough to compare one maximal word of S extended by the outer group of Z. The full TraceChains proposition asks for every source word of every pair. The smaller target still needs a proof uniform in S and the two closed typed maps. No parametricity, restriction on impredicative instances or typed intermediate conversion assumption.

## Work plan and falsifiers

1. Keep one execution and its terminal stack when choosing a child. Give a demand a fresh number and a newly created domain gate its parent. Copies preserve the creating event. Test a copied root inside a gate from another root, and a private operand containing older choices. Do not infer a single origin from all free names of a closure.
2. Relate both endpoint typings on that execution to old-name expansion and the later bit test. Use the same selected occurrence. A merged free name is insufficient. Coordinate identification of the original free occurrence with [17-RETURN-R2](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744191455).
3. Obtain both parity equations and produce strict suffixes at a repeated root. A child chosen from a new stack, a silent loss of a type argument or an equality in place of strict descent breaks the proof.

The experiment is separate from the published library. The [issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) records the checked revision and next obligation.

## Ordinary synchronization

The initial [review packet](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2ea5ca6941e1c136eaa5c58cb4790b08150f6bdd) ran through fresh Audit replay. The last reporting check looked in a truncated log. It now reads the complete `Audit.out`. The comparison covered 10,180 closed types of sizes 2–10 and the parity script examined 1,510 open equations. These are controls only.

[SupportSplit](../experiments/trace-replay-117/cert/SupportSplit.md) and [Tied](../experiments/trace-replay-117/cert/Tied.md) join the two trees by determinism of Hit. Given both typings and raw left inversion, `Tied.together` produces a Link. All children share the projected terminal stack, with a held typed argument, a recorded closure and its clean environment. `Tied.sufficient` assumes OneChain for Z(S) into S. Ordinary projection forgets gate labels. It cannot establish agreement between two numbered observations.

## Numbered execution

Start with [the checked support inputs](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/21a718e33d06ca8914613da29ed984d58e4984c3). [Numbered.liftRun](../experiments/trace-replay-117/cert/Numbered.md) accepts any actual FirstPass.Exec and decorations for exactly its head and stack. The decoration of a code closure includes a decoration for each saved value. A fetch restores the indexed entry. A lambda saves its actual operand. Type instantiation retains the original operand. A gate has both indexed environments and a list pairing the two values of each inherited slot. This list can contain unused slots. **Only slots free in the written type count towards a graph edge.**

Every gate demand contributes a new event to the history. Its length before insertion numbers the event. A written arrow puts a new gate around the actual argument. Its label gives its birth, the parent event, the reverse path of written arrow positions and the inherited slots. A written universal allocates a choice. A terminal operation leaves the argument labels intact. A saved copy retains all existing labels, even on a previously unopened root. Birth and choice counters are monotone. Numbers are local to each branch after a fork.

[Numbered.fromRaw](../experiments/trace-replay-117/cert/NumberedTree.md) uses the two typed maps and raw equation to obtain a Tree directly. It preserves the endpoint environments, W, Fit, Has and the ordinary occurrence evidence from the support packet. Each node fixes one history and terminal deck before considering its children. A child receives exactly the label at its position and the parent's final counters and history. Selection is unique. An identity retraction gives a tree on every closed type. A separate control selects different labels from two equal references and rules out swapping them.

**Limit.** The initial reference labels here are their names. Distinguishing two stack positions does not yet distinguish every syntax leaf of an expanded saved closure. See [the separate leaf selection test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744883418). The Saved extension at a node is existential. It need not be the colouring of a chosen historical component. This construction uses the actual closure machine directly. It does not assume that erasing it gives a numbered SamePass execution.

`Numbered.sufficient` requires only `Numbered.Needed`. Start from the one tree with false initial bits, select some maximal word of S and certify the itinerary of one continuation extension. Still open are historical incidence and colour transport for the two parity equations, then the strict suffix and containment witnesses. No result here gives that itinerary yet.
