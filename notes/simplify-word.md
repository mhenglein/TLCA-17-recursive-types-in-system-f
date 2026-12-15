# Word transfer by deleting even tests

15 December 2026 · 17-SW · [Issue 121](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/121) · [C154](../research/claims/C154.md) · [Base bdb2517](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bdb251766ab4a71aa7d56cfa333c0a3d9fdc09c3)

**Draft result.** Lemma 5 follows by a different comparison argument. A single forward sweep replaces the choice of connected components, the clique and shortest-path arguments, persistence of roots, and refinement into smaller components. The argument retains the recorded execution, both parity tests and the projection of one edge. It gives no independent derivation of those inputs. The saving is local.

For example, suppose reception 0 and reception 1 occur free together in a gate. A copied root produces a separate reception 2 at the same written binder as 0. On the list `[2,1,0]`, every legal test has sum equal to its bit at 2. Taking the first positive reception of the all-one test would choose 0, which cannot reach 2. Delete the even test on 0 and 1 together. This leaves exactly 2. [The Lean control](../experiments/simplify-word/Controls.lean) constructs that stock from three openings. It tests the graph argument alone, without asserting that a particular program returns the list.

## Statement and inputs

Use [the paper's words and order](../paper/word-transfer.tex#L103-L156), read from inner to outer. For closed System F types U,V and closed e : U → V and d : V → U, assume raw conversion d (e p) =βη p at a fresh p : U. Then every word in U is bounded above by some word in V. [The checked statement](../proof/Printed.lean#L9-L14) asks explicitly for V in scope and both closed typings. It imposes no execution hypothesis. [Conversion](../proof/SystemF.lean#L114-L125) includes both β rules and both η rules, even allowing untyped intermediate expressions.

Use [the recorded passes](../proof/Odd.lean#L185-L190) derived from that equation. Each source spine is probed by fresh names. Each returned binder x has a list L(x) of reception numbers from this pass. The argument for a child is the actual argument on that same terminal stack. Index receptions by birth order. The stamp of a reception is the first index of its demand. A test assigns bits to receptions, with equal bits on any two retained slots free together in a gate. A hit means the sum on L(x) is one modulo two. Use the following facts from the base.

1. On a gate opening, old slots used by any new gate were free in the entering gate. Thus all those retained old slots already agree. A fresh reception projects to this demand's written binder. A pair free together gives a horizontal step at equal stamps and a downward step from smaller to larger stamp. A forward path uses these pairs with nondecreasing stamps. It lifts any witnessed length back to its beginning, strictly if the stamps differ. It also lifts ownership of a region, meaning a child owned by the binder and all its descendants. [Projection](../proof/Projection.lean#L122-L228) and [location](../proof/Region.lean#L32-L56).
2. The all-one test hits every binder. For any legal full test at entry, give gates the bit of their free slots, choosing zero for no free slots. From then on, let every new gate and reception inherit the demanded gate's bit. One used inherited slot with unequal endpoint parities forces hits throughout the child and its descendants. [Whole history](../proof/Paint.lean#L8-L57).
3. At a real pass boundary one may instead retain just the later receptions. For any legal such test at a descendant, the two endpoint parities have the same difference for all used free slots whose names were introduced since that boundary. In particular the local binders sharing a child have equal list sums. A binder passed down to a deeper child keeps its difference since descent swaps the pair. [Suffix typing](../proof/Shadow.lean#L486-L503) and [the slot calculation](../proof/Routes.lean#L270-L289).

Copies preserve births. A fresh demand on a copy still creates new receptions. Private compound type operands do not create edges from inside their payloads. The second typing in item 3 is still needed for them. No bound on copying, restriction to atomic instantiations, or additional conversion law is used.

## The replacement argument

**Sweep.** Fix a legal test b, a prefix of the numbering to preserve, and a property P of retained receptions closed under forward steps. Suppose every retained positive in the prefix satisfies P. There is a legal subtest c agreeing on the prefix whose retained positives all satisfy P.

Process whole demands in order. For each retained fresh i, keep its positive bit precisely if it satisfies P and either this demand starts before the prefix ends or a retained free slot in the entering gate is still positive. Keep omitted prefix entries unchanged. This prescription respects even a prefix ending inside a demand. Two fresh slots used together agree by horizontal closure in both directions. In a mixed pair an old positive forces the new positive by forward closure. Conversely, if the new bit survives, the old bit was originally one. It survived either because it belongs to the fixed prefix or because all retained old slots in the entering gate agree. Old pairs already agree. This proves [sweep](../experiments/simplify-word/Sweep.lean).

**Length without a chosen root.** For any legal test restricted to the current pass, a hit at x implies that *some* positive in this pass projects to a binder supporting at least the specified length at x. Induct on the path witnessing the length. Length one needs only a positive list entry. A horizontal step preserves the hit by item 3.

For a downward step follow the old slot until the selected younger binder shares its child. Keep the original cutoff. At every intervening pass extend the legal test by ordinary inheritance, then sweep with the entire previous history fixed and P equal to forward reach from any retained old positive. Thus each new positive lifts strictly to some previous positive, as pass boundaries separate stamps. Previously positive slots retain their bits. At the younger binder, item 3 gives a hit. Raise the cutoff to its own pass start. This only relaxes the equalities, and the whole younger list survives. Induction gives a positive there. Lift it back, strictly across that last pass and at least weakly through all skipped passes. This supplies the extra unit of length. See [raiseTest and highOfHit](../experiments/simplify-word/Raise.lean).

**Choosing one site for nesting.** At a full-test hit, let r be its first positive. Sweep with prefix through r and P equal to forward reach from r. If the resulting test is even on the list, subtract it by exclusive-or and repeat. This preserves the hit and lengthens the zero prefix. The finite list rules out exhaustion. The [surviving odd test](../experiments/simplify-word/Pivot.lean) is supported entirely forward of a single original positive r. Restrict it to the current pass and apply the length result. Lift the answer to r. The bound is strict if r predates the pass.

For an owned child, horizontal steps preserve the hit. Give gates the surviving test at this cut as in item 2. Every positive gate is in the projected binder's owned region by item 1. All subsequent positive gates and new positives stay there by inheritance, even when the new gate has no free slot. An old positive is either in that region or on the same spine type as r, by following its forward path. This is all that must be carried through skipped children. At the next choice, the new pivot was positive before thinning. It is therefore inside the region or on the same spine type and older than this pass. In the latter case its new length bound is strict. [chooseSite](../experiments/simplify-word/Nest.lean) needs no equality of reception identities between choices.

**Finish with one suffix.** Carry the actual outer suffix s. At a chosen parent X require that each w extendible there by every witnessed parent length yields a target word at least w followed by s. At the top s is empty and w itself suffices. For a new letter n with target witness z ≥ n, put n in front of s. If z is larger, w followed by z already wins for this suffix. If equal, the inside alternative holds whenever there is a parent. Lift w followed by z to the owned child and append any parent length. Apply the previous requirement. This proves [Room.push and transferWord](../experiments/simplify-word/Suffix.lean) by induction on the word, including inherited and empty words.

## Consequences and limits

For Z(S) = ∀A.(S → A) → A, the largest word of S grows by appending 1 in Z(S). Transfer rules out recovery through S. [Parameter.noParameter](../proof/Parameter.lean#L212-L220) applies the same proof to the shared parameter ∀X.X. [Open.noRetraction](../proof/Ambient.lean#L69-L89) discharges every finite well-formed common context by substitution. The unchanged [open specialization](../proof/Flexible.lean) ignores the recursive call, uses the given X → S, and contracts twice by term η and once by type η. Thus [noMendler](../proof/Printed.lean#L17-L27), [noRecursor and noUnfold](../proof/OpenTarget.lean#L20-L29) still follow. This is a necessary test for a translation preserving the ordinary System F fragment. It says nothing new about the strictly positive reader alone.

Two tempting shortcuts fail. Choosing the first positive without cancellation fails on the three-opening example. Keeping only later bits without changing the cutoff may destroy legality. In the first two openings 0 and 1 must agree. The test zero at 0 and one at 1 is illegal there, as proved by `Check.shortcutFails`. The actual proof weakens equalities only when using the suffix test at a real boundary. The third opening is a test of copying at the history level. The [private compound control](../proof/Compounds.lean#L142-L154) also runs unchanged apart from its import.

## Checks and cost

From the draft checkout, run the following with Python 3.12 and Lean 4.33.1 including leanchecker.

```sh
python3.12 -B experiments/simplify-word/replay.py
python3.12 -B scripts/check.py
```

The [driver](../experiments/simplify-word/replay.py) pins the base's [manifest](../proof/sources.sha256), verifies all 40 hashes, and builds a separate set of modules in a fresh temporary directory. It prints the path. Inspect the assembled files there and read Audit.log and kernel.log. It retains selected lines of the old modules, generalizes the slot test to arbitrary legal bits, and compiles the new proofs in place of the previous comparison. The old component theorems are absent. No source under proof/ changes. The driver is specific to this base. Import the experiment through this build, since its temporary modules are absent from the normal proof directory.

Local PASS with one thread and warnings as errors. All 44 modules replayed under `leanchecker --fresh -v Audit`. The driver compares 73 unchanged axiom lists and checks 10 new lists. The transfer and obstruction depend only on `propext`, `Classical.choice` and `Quot.sound`. No admissions. The repository infrastructure check is separate. It does not run this draft experiment.

| Lean scope | Base | Draft |
| --- | ---: | ---: |
| Comparison declarations | 115 | 81 |
| Comparison code lines | 1,213 | 1,056 |
| Comparison whitespace tokens | 10,696 | 9,068 |
| Code lines including all imports of Descent | 5,642 | 5,485 |

The comparison counts Components, Projection, Region, Node, Length, Paint and Descent against all eleven corresponding generated or new modules, including reused text. Both sides exclude controls, the audit, Python and downstream applications. The driver skips comments and blank lines, splits code on whitespace, and counts named top-level definitions, theorems, structures, inductives and abbreviations. These are source measures. They say nothing about kernel time. The declaration count falls by 30% in the comparison, but its code lines fall by 13% and the total through Descent by only 2.8%.

**Handoff.** Draft only. Independent review remains open. The next useful question is whether one invariant can prove both parity inputs while still transporting an omitted old compound through later type applications. The present sweep starts after those inputs and does not resolve that question.
