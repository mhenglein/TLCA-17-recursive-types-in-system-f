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

## Two equations on the same stack

[Input revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4c3ac757e4304b1c7bbaac51e7d38a501d714c2b) · [Test source](../experiments/trace-replay-117/cert/Sides.md) · [Axiom checks](../experiments/trace-replay-117/cert/BranchAudit.md)

**Question.** Can one read the two parity tests directly on the actual typed run, with no separately constructed evaluation of a recoloured term? For a whole-prefix colouring satisfying `Since`, yes at each pass. This does not give the suffix argument.

Write F(a) for the xor of the reception bits on the outside of a, stopping at the first non-reception constructor. Write C for the xor of the entering gate bits during the pass. The hypothesis on each new event is exact. Its written type is scoped by the slot list. Each slot free in the written type has the gate bit. All new choices and all new domain gates get that bit, even if unused. There is no inheritance requirement on events before the cut. These colours are independent of the auxiliary initial false bits in `Needed`.

Use the side q of the current head to interpret its pending stack. Ordinary frames keep the side. An up or down frame for i changes it by bit(i). A reception on the argument of a written universal makes the very same change. When a written arrow wraps an existing argument, the change on the new gate cancels the change of side. A terminal uses its written slot, so either conversion or cancellation gives the required change. This works for pending arguments beyond a received compound. An argument buried inside a compound never becomes a bare type operand by this test.

A saved closure has one side for the code and the actual bindings under that code. A nested gate changes side independently, so a fetch restores the side of the saved value, including any further gates. `follow` preserves this interpretation through every step. The region of the contributing reference is q xor C. This computation uses the particular run, including all its demands. It requires neither a unique syntax label for every copy nor a choice of another run.

`Outcome` records the exact final annotated type under the stack. `result` preserves it even when intermediate casts meet ordinary applications. At the surviving reference, Fit forces the written prefix and Shape identifies the fresh operands. Only the tail then consists entirely of casts. Across that tail, side xor F(current atom) stays constant. Hence `onePass` gives both conclusions.

1. The two terminal atoms have F values differing by C.
2. Every actual type argument along this written spine has F value C, including an argument to a vacuous quantifier.

Every selected argument starts on side q xor C and expects the earlier input at side q. Thus `nextPass` forces the same C, given the corresponding `Since` condition on that segment. The fresh-name bounds are explicit. The first seed satisfies `initial`. The nonzero control opens a universal gate with a real down frame. The opposite choice bit fails the event test.

**Review limits.** A reader flagged casts before ordinary arguments, copied gates, and reused numbers. We keep casts through all steps. Only the last tail is cast-only. The event index is the length of the accumulated history, which never pops. Branches may reuse numbers after divergence. No global uniqueness across siblings follows. A bare Tag and the loose general lifting theorem do not certify the written path or freshness for arbitrary starting labels. These must follow from the actual start and the construction. [CheckTree.leaf](../experiments/trace-replay-117/cert/CheckTree.md) checks the merged name only.

**Still needed.** Derive admissible event colours from historical incidence. For shortened suffixes, an omitted choice can be present at a terminal, so the colour rule for a whole prefix cannot simply be reused. Derive equal old-variable counts there by expansion or another invariant. Then construct the historical root and strict suffix witnesses for the maximal continuation extension. The direct local comparison removes a second execution from this part of the argument. No negative answer follows yet.

## From raw conversion to the whole-prefix comparisons

[Input revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1ec51261c6d98ffa46577dc1bcd9deb24e4c0aa1) · [Forest](../experiments/trace-replay-117/cert/Forest.md) · [AllPasses](../experiments/trace-replay-117/cert/AllPasses.md)

**New result in the scratch test.** `allPasses` takes the target scope proof, the two map typings and the raw open left inverse. No colouring, second execution or trace premise. Its Passes tree fixes an execution, stack and history at every node. `DataAt` permits a new comparison on the same node or continuation of one from an ancestor. The current colour extension is shared by all children before choosing a branch. On a child, Expect at its required reference forces the head back to the earlier side, giving the same difference C. A new cut may start over by `reset`. This does not require combining numbers from sibling branches.

**Why historical gates suffice.** The stock Born starts with the sole gate of the target. Each event adds precisely its written arrow domains, including discarded ones. Every element of a saved environment remains in scope under fetch and copying. A branch's next event number is the length of its entire history. The parent of any emitted gate denotes a unique earlier event. Its path adds one written domain position. `uniqueBirth` rules out conflicting gate types or tags at a given birth. Every slot list is duplicate-free and all slot numbers precede the current counter. By `olderSlot`, every older slot used in an emitted gate was free in the one entering gate. A compound supplied at that slot cannot change this conclusion.

**Choosing colours.** For any retained range, choose bits equal on the free slots of each written gate. These are exactly the defining edges of the incidence graph. `cutValid` sets a gate bit when it meets a retained one. Empty gates, even nested unused roots, start at zero. `propagate` extends the colouring through a pass, retaining all old bits including historical, discarded gates. Thus older assignments do not have to change. For the whole prefix, `whole` supplies the earlier `Since` hypothesis. `paintedPass` then gives both equations and the side information at every selection.

**Boundary.** For a shortened suffix the new `Segment` controls only retained slots. Converting it into `Since` for an omitted terminal would be unsound without further evidence. Need the old-variable equality for this case, the source and target paths through actual written groups, and the strict suffix inequalities. [17-RETURN-R3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7745369740) owns the separate leaf comparison. The present route does not infer any equality of labels from an equality of reference names.

## Omitted choices and the all-one test

[Input revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c0d5ca9db0ef96788f09dfc5ae250a8a9170693b) · [Shadow](../experiments/trace-replay-117/cert/Shadow.md) · [Ages](../experiments/trace-replay-117/cert/Ages.md) · [Odd](../experiments/trace-replay-117/cert/Odd.md) · [Tests](../experiments/trace-replay-117/cert/SuffixTests.md)

**Question.** When two written slots were already joined through a now omitted choice, can a suffix comparison still distinguish them? Assign bits constant on retained slots in each written gate. Keep the earlier external-name and reception counters as a pair (low, keep) at the start of each pass.

**Timing.** At entry every exterior name in the stored code and gate environments is below the current external-name counter. The argument is structural, including the interior of arrows, quantifiers and saved receptions. The fresh arguments in this pass lie below the next counter. A new reception takes the current number and saves its complete operand. At every descendant a reception numbered below keep can still contain only names below low. Fetch and ordinary substitution preserve that property, including under copied gates. References need no environment test since they never initiate a new elimination in the closure machine.

**Second typing.** Expand each reception recursively, changing the current bit by its choice bit. Mark an exterior atom only if it is at least low and the final bit is one. A mark is data in the second typing. The actual run and the System F equations are unchanged. At a retained free slot, crossing the gate cancels exactly the change at the reception. At an omitted slot, neither endpoint contains any name that can be marked. Thus the two expanded instances agree on every free slot of the written gate. The entire expanded private compound agrees even if it contains quantifiers.

In this typing a gate is transparent. The proof of `sameRun` follows the given Exec and retypes its stack. Both casts leave the second type unchanged. Every ordinary argument beyond a cast must still type. In a type application a bare future variable must retain its exact name. This restriction is preserved by the actual code environments on fetch, either lambda step and both application steps. Private compounds stay compound. No existence of a second execution is postulated.

The required head has **one** second declaration, at some bit q. Read the whole spine there. By the stack test every future type operand is the literal fresh input. The final marked atoms agree. Each child exchanges the actual supplied and expected declarations. Its reference is a fresh frame of the earlier input stack, so a previously accessible name cannot supply that declaration. `recover` descends into every such child, retaining the same initial bit. Thus at every free variable introduced since low the difference of the two exterior reception parities is q. This is `Coherent`. The value of q is shared even across different free slots in different subdomains of the type being compared.

**Base oddness.** With every choice and gate bit one, the arriving reference 0 must be on the far side of the root gate. The two closed code environments contain unused dummy entries also named 0. `Real` uses the bound on accessible entries to exclude them. The first pass therefore has odd change. The earlier `Expect` test exchanges the sides down each selected argument and forces odd change again. This applies to vacuous written type applications too.

**Checked interface.** `Shadow.fromEquation` takes only target scope, the two closed typings and raw open conversion. It produces `Both` with a fixed numbered run at each node, OlderRule for every previous pass boundary, DataAt for the whole-prefix comparison and odd actual type-argument transfers. In the positive control the old private operand contains a bound and an earlier exterior name. Its omitted slot can disagree with the gate bit while marked types still agree. Replacing that name with a later one violates both the timing condition and the type equality. Identity retractions instantiate the combined theorem on every closed type.

**Outstanding.** Convert the local endpoint differences to counts on the corresponding source paths. Select components, project their roots to written groups, prove strict descent for retained suffixes and build the itinerary. In particular the old-variable rule quantifies over earlier physical pass boundaries, not arbitrary deleted subsets of choices. No unconditional proof of `Needed` or `TraceChains` is claimed.

## From binder positions to directed paths

[Input revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ca1b010746bfbd8d3b3d4bd9a5a77b0fcd8e4f1d) · [Routes](../experiments/trace-replay-117/cert/Routes.md) · [Components](../experiments/trace-replay-117/cert/Components.md) · [Two demands](../experiments/trace-replay-117/cert/TwoDemands.md)

**Transfers.** At a written binder use its position in the mixed elimination stack, preserving type arguments. The list on the outside of that actual operand is strictly decreasing from the last reception to the first. `actualRange` and `onlyHere` put the entire nonempty, odd list in that pass's half-open interval of choices. Nothing inside a compound contributes. The list of preceding written binders at a domain gives the correspondence with the free de Bruijn slots. Each such slot is either the actual transferred operand against the fresh variable or the inherited pair in the other order. Under the old-variable condition, `togetherAt` gives one common xor across these incident slots.

**Components.** Define two retained choices to be connected when every bit assignment constant on the written edges agrees there. The indicator of any one class is itself constant on the edges. Given an odd sum, remove an entire even class at a time to find an odd class. `noJoin` proves equivalence of the old and new connectivity tests on earlier choices. The backwards direction extends the old class indicator by the actual run.

**Directed paths.** The stamp of an allocated choice is the first choice number of the demand allocating it. If two older choices have edges to new choices of the same demand, both were free in its entering gate. This is `clique`. Pick a component's least numbered member. From it follow edges in nondecreasing stamp order. If an earlier neighbour enters the reached demand, compare it with the predecessor that first reached that demand. They already share an edge by the clique lemma. Induct on the shorter path to the predecessor. Thus forward reachability is closed under every edge. Its indicator separates no member of the component, giving `directed`. Choices at the same stamp may be distinct. This argument gives one earliest group up to same-stamp reachability.

**Refinement.** For a component with odd count on the current pass, apply the odd-class selection to its parts after shortening the suffix to this pass. The part's least member is between the pass boundary and a counted choice. If the old root predates the pass, `strictPart` gives a strictly larger stamp and a forward path from it to the new root. The test opens ∀A.(∀B.(A→B)→A)→A. The emitted domain A→B joins the choices. Omitting A separates them. The strict-part theorem applies to the actual second gate run and the singleton transfer list for B.

**Independent input.** [17-RETURN-R3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7745886020) at [19d89ad](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/19d89ada6dfc10d6d7829847065008a5e75cc56e) remains on its separate branch. I rebuilt its ten modules in separate scratch with the full draft imports in place of its trimmed BaseB, and used `Colour117.winner` on a Tree head to recover the input address. A fresh kernel replay of this application passed. No dependency on that result is introduced here.

**Next gap.** Project directed steps to the written domain relation. For a change of stamp this must be a strict height step. For a new bit-one component outside the previous component, trace its first coloured cut gate back to an owned child. Combine those two descents along a maximal source chain. A later stamp by itself is insufficient. No general exclusion has been derived.


## Does a strict change of stamp give a strictly longer written path?

Input [d6e3fb3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d6e3fb383c47ae374f6f88163633b0169b9b962b). [Written](../experiments/trace-replay-117/cert/Written.md) · [Endpoint](../experiments/trace-replay-117/cert/Endpoint.md) · [Projection](../experiments/trace-replay-117/cert/Projection.md) · [Region](../experiments/trace-replay-117/cert/Region.md)

**Written words.** A letter is the length of a witnessed path of written binders. Crossing a shared domain at the same node costs zero. Descending to a younger binder via a common domain adds one. Assemble the words from the inside out, allowing a skip to any child. This definition needs no numbering of the static components. It admits a finite lexicographic maximum and extends a word by 1 under Z. Thus it suffices to return just one extended maximal word to a word at least as large in S. This alternative premise is `RouteGoal` in `conclude`. It makes no change to the original law and does not identify the two word definitions.

**Comparisons.** At the actual pass the full colour comparison gives the same bit for every free slot and every new transfer. For the shorter suffix we need only equality between incident slots. We do not assert that the suffix bit is the colour of an identified occurrence. `simultaneous` keeps the full comparison on the same recorded stack.

**Projection.** Label every allocated choice by its written binder. Record the types of all in-scope slots in the gate and their origin when they came from a choice. Each shared edge projects to a horizontal step at the same stamp or to a vertical step at strictly increasing stamps. Consequently `projectedStrict` lifts any witnessed length at the refined root to a strictly larger one at the old root. The label of each old choice is unchanged on extending the run.

**Location of fresh roots.** Start with one component positive at the cut. Follow the actual coloured gates, retaining their captured slots as the stack grows. `nextRoot` locates a new positive choice either in that component or in a written subtree reached through a domain owned by it. This assertion is about the supplied colouring and layout. It does not assume that a hidden compound has a single choice of origin.

**Remaining step.** Carry an odd count at a source binder along its written horizontal and vertical steps on that same run, then combine the length and location statements along one extended maximal word. No proof of `RouteGoal` yet. The independent occurrence argument remains a separate test.

## Can the same odd component be followed across intervening domains?

Input [d78048e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d78048ecb2d8dd8a52282800566fcd8575d957e6). [Node](../experiments/trace-replay-117/cert/Node.md) · [Length](../experiments/trace-replay-117/cert/Length.md) · [Paint](../experiments/trace-replay-117/cert/Paint.md)

**Fix the head.** A visit carries the layout and free slots on arrival. A stop fixes one actual run and deck before comparing any colours. At a shared child, the shortened comparison gives the same count for both incident binders. Along a sequence of domains the old pair simply changes sides. Its two routes contain only earlier choices. The component test on those choices is unchanged by no-merge. Thus the parity difference persists with the same earlier name and root. When the younger local binder shares a child with this variable it inherits an odd count. Refine at this later pass, use the path from the earlier to the later root, and lift the resulting strict increase back to the original layout. This proves `lengthAt`.

**Full component.** In `fullLength`, refine once more from the entire prefix to the current pass. Every length transfers. A root older than the pass permits a strictly longer path. In `ownedVisit` the initial cut at choice zero is still in the list of pass boundaries. This lets us change the representative horizontally while keeping the count in the full component.

**Skip arbitrary domains.** At the first owned child the opposite slot forces the change bit. The incoming side on each actually selected argument then forces the same change at subsequent passes, including passes with no used inherited slots. `belowReady` keeps this information through any skipped domains. With the original cut retained, `selectRoot` finds either an odd component inside the parent or the very same root from before this pass. All comparisons use the same terminal stack for each visit.

**Independent check.** I rebuilt the 24 modules of [17-RETURN-R3 at 178bb62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/178bb62b7168499a539a5a2496016835f56c8413) using full draft imports instead of the extracted bases. A test deriving both `Shadow.Both` and `Colour117.Matched` from exactly the same assumptions passed fresh kernel replay. This tests interface compatibility, not identity of the existential witnesses. The direct argument has no dependency on that alternate proof.

**Next step.** Compare the resulting words from the inside out. On reuse the strict gain must dominate every remaining outer suffix. Otherwise the inner word can be attached to the parent via its owned domain. `RouteGoal` remains to be proved.
