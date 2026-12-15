# Carry the contributing occurrence through one numbered execution

Draft for [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117), 15 December 2026.
The question is whether the two colour comparisons at a cut of the
[parity argument](global-parity.md) can use the same free occurrence, gate
copies and prior choices. A fresh proof of the same unmarked output would
leave this undetermined. The plan is to locate the occurrence once, lift
each transition with its full payload, and interpret those payloads in
both comparisons. This is a local question in the proposed obstruction.
The global height argument and the original open recursion problem remain
separate.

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

## Recheck

From the checkout root, run

```sh
python3.12 -B experiments/colour-occurrence/check.py
```

The [driver](../experiments/colour-occurrence/check.py) uses Lean 4.33.1
with one thread, temporary files outside the checkout and warnings as errors.
It prints source hashes and checks the listed declarations for dependencies
outside `propext`, `Classical.choice`, `Quot.sound`. It uses main
[8d16281](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8d16281293f59523da3f0012b9b4bb73c59ddb6a) and exact ranges
from [4c3ac75](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4c3ac757e4304b1c7bbaac51e7d38a501d714c2b) and
[1ec5126](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1ec51261c6d98ffa46577dc1bcd9deb24e4c0aa1). These are draft
dependencies. The latter adapts the [0862f03](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0862f0336386f347ae9c5d20019e35d0d2b99fb5)
selector to the numbered packet. [c0d5ca9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c0d5ca9db0ef96788f09dfc5ae250a8a9170693b)
supplies the birth graph and extension theorem. [d6e3fb3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d6e3fb383c47ae374f6f88163633b0169b9b962b)
supplies the route and component definitions. The four combined inputs
have pinned SHA-256 hashes. If those Git objects are absent the driver needs GitHub CLI read
access. No changes to the formal library or its imports are needed.

**Checkpoint.** Local Lean checks through `BridgeBits` passed. The next check is to retain a single cut’s labels across several child passes and read off the exact transfer lists. No global replay, independent review, integration or publication claim.
