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
selector to the numbered packet. The two combined inputs have pinned SHA-256
hashes. If those Git objects are absent the driver needs GitHub CLI read
access. No changes to the formal library or its imports are needed.

**Checkpoint.** Scoped Lean test through `Control` passed. Reconstructing the
two colour interpretations with the older assignments inside private operands
is the next test. Neither parity deduction is assumed. No global replay,
independent review, integration or publication claim.
