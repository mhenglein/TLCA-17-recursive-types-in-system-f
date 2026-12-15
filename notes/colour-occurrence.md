# Carry the contributing occurrence through one numbered execution

Draft for [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117), 15 December 2026.
**Result.** The same numbered execution works for both colour comparisons.
[**fromRawJoint**](../experiments/colour-occurrence/Joint.md) starts with
arbitrary System F types `U,V`, `V.ok 0`, closed typings `e : U → V` and
`d : V → U`, and raw open `d (e x) =βη x`. It constructs a run to the
reference for `x`. Every numbered answer to that reference supports both
readings. The proof tracks the selected occurrence, copied gates and older
choices inside private type arguments.

To read the result, use `Rooted` for the nonempty starting case. In
`Joint`, the caller supplies the answer. First fix the source position,
the two labelled decks, and both event logs. Each deck then supports all
its comparison plans. At any selected mixed position, take the last two
outputs `Matched` and `Walk` and apply `Walk.rejoin` to the next answer.
This works for any branch. Numbers allocated after siblings diverge are
local to each branch.

The theorem supplies the occurrence and history step of the
[parity argument](global-parity.md). It is conditional on the raw
retraction equation. It does not prove or refute a Mendler law, or
check the lead's separate descent proof. For a concrete case where the
two inherited probe labels **agree** but only one position can return,
see [**Nest.sameTwo**](../experiments/colour-occurrence/Live.md).

## Locate the winner

At any head of `Cut17.Numbered.Tree` take its `Has j Γ x t`, unpacking of
the actual saved value, `Γ[i]? = some t`, raw `Conv x (.var i)`, and
the very `Run` given there, from the canonical entry deck to a reference
with name `i`, declaration `c` and occurrence tag `o`. The gate numbers,
saved environment, prior history, final deck and both counter intervals
are fixed. No normality or restriction on type instantiations is needed.

[**winner**](../experiments/colour-occurrence/Winner.md) gives the unique
key `k` of the contributing free use in `selected Γ x`, exactly one
occurrence there, and raw conversion of that split term to variable `k`.
Write `b = k / Γ.length`. An independent lookup on the **input** at leaf
`b` returns `(i,o,c,path)`. The lifted run ends with mark `cut b`, the
very path in that lookup and the old declaration at that path. Any initial
labelling of the entry type environment is allowed. Uniqueness refers to
the split key and recovered input address. Gate copies that become identical
after copying one already marked argument can still be demanded separately.

1. [Use](../experiments/colour-occurrence/Use.md) indexes the saved
   environment by syntax use, then by variable. Its offset counts expanded
   variable leaves to the left, with bound variables costing one and their
   lookup returning no free address. The substitution lemma `readSub`
   handles both binders. [Mark](../experiments/colour-occurrence/Mark.md)
   relates the initial marked value to the syntactic selector from
   [Choose](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/1ec51261c6d98ffa46577dc1bcd9deb24e4c0aa1/experiments/trace-replay-117/cert/Choose.md).
   A captured value used twice receives two offsets. A later β substitution
   copies the entire already marked argument.
2. The split conversion gives a neutral with even head `2*k` by soundness
   of the pure model. Fresh probes have odd heads. The
   [local moves](../experiments/colour-occurrence/Steps.md) and
   [gate openings](../experiments/colour-occurrence/Aperture.md) preserve the
   marked evaluation with its argument list. At the final neutral, injectivity
   of the head forces a cut leaf and `i + Γ.length*b = k`. The declaration
   bound gives the quotient. Both η rules are included in the input
   conversion through `R2Split.select` and `erase_conv`. This use of the
   model compares terms already marked at source. The original erasure
   would not determine the mark.
3. [Locate](../experiments/colour-occurrence/Locate.md) reads the syntax
   independently of the transitions. Each gate records its first expanded
   leaf, tag, written domain and both actual environments, nearest gate first.
   [Track](../experiments/colour-occurrence/Track.md) proves that every
   accessible cut mark reports the corresponding path, display tag and
   declaration, including positions under nested binders. Unused entries of
   total saved environments need no fictitious source address.
4. [Trip](../experiments/colour-occurrence/Trip.md) indexes the lift by
   the actual decorations and deck at every step. `Trip.history` projects
   the exact event list followed by the unchanged old history. Event
   identifiers advance from the length of that history. Each event issues
   exactly the original consecutive choice and gate numbers, including
   empty intervals. A copied gate keeps its birth. A demand receives its own
   event number. [Child](../experiments/colour-occurrence/Child.md) lifts
   every selected slot of **this** deck uniquely, including positions past
   either kind of terminal conversion. Its stored labels survive.

[Adversarial check](../experiments/colour-occurrence/Control.md).
In `((λx.λy.y) z) z` both accesses use one saved gate and display tag
31. The bound leaf occupies 0. Addresses at 1 and 2 have equal tags and
different first-leaf positions. The marked term converts to 2. Conversion
to 1 is impossible. This checks the selector and the independent lookup.
It does not posit a complete retraction with this term.

## Type both comparisons on that lift

[**fromEquation**](../experiments/colour-occurrence/EveryPass.md) has
the following premises for arbitrary finite System F types `U,V`.

* `V.ok 0`.
* Closed typings `e : U → V` and `d : V → U`.
* Raw open `d (e x) =βη x` at variable 0.

The conclusion is a `Matched` tree. At every head a single numbered pass
and [**SamePass**](../experiments/colour-occurrence/Both.md) witness
supply the split key, source address, marked deck, history and log **before**
the universal quantifier over comparisons. Every actual child pick takes
its marked argument from that deck. The same statement starts afresh at
each child. The statement is conditional on open inversion. It does not
infer such maps at a particular carrier from an unproved recursion claim.

* [Plans](../experiments/colour-occurrence/Plan.md) choose a starting
  pass for the shortened comparison, or all prior passes for the binder
  comparison. The graph uses only slots free in each written domain
  at birth. It includes discarded gates and isolated choices. For any
  retained seed, [samePart](../experiments/colour-occurrence/BridgeBits.md)
  proves that the indicator for paths in this graph equals the lead's
  `Shadow.part`. The theorem also works for every assignment constant
  on these edges.
* [Stock](../experiments/colour-occurrence/Stock.md) and
  [CutDates](../experiments/colour-occurrence/CutDates.md) derive the
  age bounds at a cut from the raw root and each selected child. All
  actual fields of closures and saved operands are covered. In particular
  an older reception contains only strictly earlier choices. Any reception
  predating a shortened comparison has no varied name even under arrows,
  private quantifiers or other receptions.
* [Expand](../experiments/colour-occurrence/Expand.md) expands an old
  reception by changing the colour **before** entering its payload.
  At the cut [cutLinks](../experiments/colour-occurrence/Slots.md)
  proves agreement at each free written slot in either orientation.
  An old instance is always inert for a later transfer. A post-cut
  reception changes just a bare fresh bit. A compound is copied in full.
  The binder comparison keeps internal binder bits, old copies and the
  bits of any fresh names inside the compound.
* [Checking](../experiments/colour-occurrence/Checking.md) builds the
  initial coloured typing from the actual `W`, birth history and old
  fields. Code retains its `Has` derivation and the labelled value of
  each captured use. A written binder accepts a bare fresh name only
  at its own colour. [Tint](../experiments/colour-occurrence/Tint.md)
  proves substitution and weakening through arbitrary nested quantifiers.
  [Reduction](../experiments/colour-occurrence/Reduction.md) preserves
  the typing through both β steps, matching conversions and cancellation.
  The conversion at a compound is the identity. A matched pair at a
  fresh atom cancels because the same choice controls both operations.
* [Receive](../experiments/colour-occurrence/Receive.md) and
  [Preserve](../experiments/colour-occurrence/Preserve.md) carry the
  typing over the common pass. Every child reverses endpoints, records its
  parent's demand and inherits its bit even when it has no free slot.
  Copies of old gates keep their prior path. The gate's line of ancestry
  and all supplied operands are checked in the common log.
  [Path](../experiments/colour-occurrence/Path.md) proves that the entire
  winning declaration and its colour use only information already at the cut.
  The future assignment comes from `propagate` on the actual run. Extending
  the history never changes that recorded declaration.

[Controls](../experiments/colour-occurrence/BridgeBits.md) check a hidden
choice under a private ∀, a compound containing both a transmitted fresh
name and that older operand, and a bare name crossing twice. Dropping the
age bound really can invalidate the omitted-slot equality. Giving a
choice before cutoff 3 the later exterior name 4 when varying names from
2 gives unequal copies. The age theorem excludes this assignment from the
actual execution.

## Keep one cut through all later children

[**fromRawBoth**](../experiments/colour-occurrence/FromCut.md) has
the same three premises as `fromEquation`. Its conclusion `Everywhere`
allows either comparison to start at each actual head. The resulting
[Walk](../experiments/colour-occurrence/Walk.md) retains the original
cut labels when descending to any later child. Every plan sees the
same marked computation. All siblings inherit the same colour extension
on their shared prefix. Numbers after branches diverge are local to the
branch.

* [Access](../experiments/colour-occurrence/Access.md) defines a second
  independent lookup, `incoming`. It reads the labels already present in
  the chosen input. [Trip.resplit](../experiments/colour-occurrence/Carry.md)
  constructs a new split along the actual moves and openings. It pairs
  references by their original expanded use. At every later head,
  `Trip.atInput` proves that looking up the unique contributing leaf in
  the carried input returns the actual surviving label, region and
  declaration, including its saved assignments. This does not infer a
  label from an unmarked variable number.
* [Select](../experiments/colour-occurrence/Select.md) and
  [Required](../experiments/colour-occurrence/Required.md) show that the
  child receives the particular parent probe at the selected mixed
  position. Older references are below its number. Further probes are
  above it. The two region roles swap. Both saved environments come
  from the exact entry and output stacks at that position.
* [Book](../experiments/colour-occurrence/Book.md) and
  [Ledger](../experiments/colour-occurrence/Ledger.md) index an alias by
  its event, supplying gate line, choice number and **actual operand**.
  A sent operand can refer only to prior events. New children and terminal
  pairs may also use receptions from this same opening. Copying a gate
  copies its birth record. [Sequence](../experiments/colour-occurrence/Sequence.md)
  proves that each of the three lists of numbers is a consecutive range
  with no duplicates. [Archive](../experiments/colour-occurrence/Archive.md)
  keeps all old assignments and their typing evidence under every further
  extension that retains the old bits. The orientation at a child uses
  [Completed.child](../experiments/colour-occurrence/Extend.md).
* [AliasTrace](../experiments/colour-occurrence/AliasTrace.md) reads the
  carried operand and the actual System F operand independently. A fresh
  name has exactly the literal `Shadow.route` of the latter, newest
  reception first. Even a bit-zero reception stays in the list. A compound
  contributes no bare transmission. Its internal aliases remain recorded.
  [Wire](../experiments/colour-occurrence/Wire.md),
  [FreshSource](../experiments/colour-occurrence/FreshSource.md) and
  [wireAt](../experiments/colour-occurrence/Counted.md) locate that same
  field for any written binder, including a vacuous binder. Its bit is the
  introducing bit xor the recorded bits along this list. It equals the
  required bit on the other side. This uses the carried typing and
  citations in the log. It does not import the direct stack parity theorem.

## Match an independently chosen answer

[**synchronize**](../experiments/colour-occurrence/Stop.md) takes a
`Walk` and **any supplied numbered run to the indicated reference**
with the same input and entry deck. The final counter values, history,
display label and whole deck of the supplied run index the result.
The caller can choose any child decoration proven `Selected` on that
deck. The corresponding continuation is again a `Walk` with that
exact decoration. Apply the theorem again at the child.

[**Trip.unique**](../experiments/colour-occurrence/Unique.md) proves
the stronger uniqueness of the marked result and log when the initial
labels agree. A ready state can stop early, so the conclusion requires
both runs to reach references. `oneAnswer` gives the corresponding
uniqueness of the underlying numbered answer. The proof distinguishes
a genuine terminal up step from cancellation. The former requires
`EndAt`, which cannot start with a down frame.

For the lead's [Stop](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/fd8ed7255e79d8ef003381c307432e17563c0197/experiments/trace-replay-117/cert/Node.md),
the interface is the field `p.run` once the inputs agree. No appeal to
proof irrelevance for hidden outputs is needed. This is a structural
interface test. The separate descent proof and its source scope are
outside this check.

### Inhabited controls

* [Trial.linked](../experiments/colour-occurrence/Trial.md) uses
  identity maps on `∀A.(∀B.(A→B)→A)→A`. The second opening is the
  lead's original [TwoDemands.second](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d6e3fb383c47ae374f6f88163633b0169b9b962b/experiments/trace-replay-117/cert/TwoDemands.md).
  The first selected child is its actual input. The lists are `[0]` and
  `[1]`, the gate births are `[1,2]`, and the first choice's bit is fixed.
* [Copied.twice](../experiments/colour-occurrence/Copied.md) uses
  `U = ∀R.R→R`, `V = ∀A.(U→A)→A`, `e x = ΛA.λk.k x` and
  `d g = g[U] (λ_.g[U] (λz.z))`. This is a genuine open inverse in
  the inhabited direction. The pre-existing birth 0 is demanded twice.
  In order the demanded births are `[0,1,0,3,4]`. The children 1 and 3
  point to events 0 and 2. Their terminal turns cancel the corresponding
  pending conversions. Both initial receptions use the private compound
  `U`. Of the three choices `[0,1,2]`, only `[2]` occurs in the final
  fresh name's list. The same file tests `ΛR.λz.f[R] z` with free
  `f` using term η and type η.

## Change the context or restart lower down

[Input](../experiments/colour-occurrence/Input.md) separates a numeric key
from a leaf position. Given the same input value, `Points v i b` says
that **every** unpacking whose split form converts to a variable must
produce key `i + Γ.length*b`. Where `i < Γ.length`, division recovers `b`.
To see why, split the actual trip once. Observe the *same* final mark
under the two interpretations of the row width. Each raw conversion
forces this mark to be a cut position. The two positions therefore agree.
The argument allows different type substitutions in the saved code.

`Realized` requires a contributing occurrence in some unpacking. At a
`Walk` both properties hold, and `incoming` reads the selected position
in the inherited input. For uniqueness even if the variable name was
hidden, take the context witnessing the larger of the proposed names.
Both names fit its width. Quotient and remainder then force the same
position and name. With the same input tape, `Walk.agreement` forces
equality of the entire target. The value alone need not determine its
labels. At the raw root the position is `leaves d + leaves e` because
both maps are closed. In `Copied.changeWidth` the same occurrence has
keys 5 and 10 in widths 1 and 2.

A fresh comparison at a child changes the roles of old and new data.
[Rebase](../experiments/colour-occurrence/Rebase.md) pairs the original
and restarted labels on the same actual operand. At entry one may
regard an entire stored field as old. This needs both the bound on
exterior names and the strict bound on every nested choice. These come
from `Dated`. Each subsequent reception has the same choice number,
event and recursively paired payload on both sides.

[Histories](../experiments/colour-occurrence/Histories.md) lifts this
pairing through each transition, including both substitutions, cancellation
and the exact ordered lists of sent operands, births and terminal pairs.
For two supplied trips, `Trip.restarted` builds both the position
correspondence and the operand correspondence from the inherited trip.
Determinism of the **marked** result on identical initial labels equates
each constructed answer with the supplied fresh answer. Thus the
correspondences hold simultaneously. `Walk.rejoin` applies this to a
`Matched` node and any supplied run, then gives both correspondences for
the caller's selected child. Inherited and restarted regions can differ.

### One test with indistinguishable accesses

Use the following [closed maps](../experiments/colour-occurrence/Nest.md).

```text
U = ∀A. A → A
W = ∀A. (∀B. A) → A
e x = ΛA. λk : ∀B.A. x[A] (k[∀C. A → C])
d y = ΛA. λf : A. y[A] (ΛB. (λa : A. λb : A. b) f f)
```

For open `x`, β steps give `ΛA.λf. x[A] f`. Term η then type η give
`x`. In the selected child the two uses of `f` have the same variable,
display tag, actual declaration and gate path. They also have exactly
the same inherited labelled probe. The bound leaf costs position 0.
A fresh split assigns the uses positions 1 and 2.

* [Nest.privateReturn](../experiments/colour-occurrence/Remember.md)
  forces the actual sent field in event 1. Its private quantifier
  encloses choice 0 on `A`. The whole comparison sets both choices to
  true. The transmitted compound keeps the inner true bit. The shortened
  comparison that keeps choice 0 has the same interior and a false
  transmission bit. Starting after choice 0 gives a false interior.
* [Nest.sameTwo](../experiments/colour-occurrence/Live.md) continues
  from the parent and restarts on this very child. It proves that 2
  contributes and rules out 1. It pairs the two logs and recovers the
  pointer from the inherited operand of event 1 to event 0, including
  event 0's actual sent name. In the restarted log the same annotated
  operand is read as old under the private quantifier.

A test that equated positions from identical display tags, or even from
the whole inherited probe, would fail here.

## Recheck

From the checkout root, run

```sh
python3.12 -B experiments/colour-occurrence/check.py
```

The [driver](../experiments/colour-occurrence/check.py) uses Lean 4.33.1
with one thread, temporary files outside the checkout and warnings as errors.
It prints source hashes and checks 81 declarations for dependencies
outside `propext`, `Classical.choice`, `Quot.sound`. It uses main
[8d16281](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8d16281293f59523da3f0012b9b4bb73c59ddb6a) and exact ranges
from the [lead's draft d45bc3b](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d45bc3b95037117061a80ae6770e0765c3d514e6).
The five assembled input hashes agree with the earlier inputs taken
from [4c3ac75](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4c3ac757e4304b1c7bbaac51e7d38a501d714c2b) and
[1ec5126](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1ec51261c6d98ffa46577dc1bcd9deb24e4c0aa1). These are draft
dependencies. The latter adapts the [0862f03](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0862f0336386f347ae9c5d20019e35d0d2b99fb5)
selector to the numbered packet. [c0d5ca9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c0d5ca9db0ef96788f09dfc5ae250a8a9170693b)
supplies the birth graph and extension theorem. [d6e3fb3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d6e3fb383c47ae374f6f88163633b0169b9b962b)
supplies the route and component definitions and the second demand
control. The five combined inputs have pinned SHA-256 hashes. If those
Git objects are absent the driver needs GitHub CLI read access.
No changes to the formal library or its imports are needed.

The driver checks the five input modules and the combined local declarations
by separate kernel replays against their imports. It does not replay Lean's
standard library from scratch. An optional trial with `leanchecker --fresh`
stopped without a result under a 28 CPU-second limit. No full library gate,
independent certification, integration or publication claim.
