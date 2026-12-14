# What may replace a deleted argument?

14 December 2026 · 17-ARBITRARY · A119 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7702387004) · base 837c28a2ccf57be6ef4763bab165ba7b8043a812

## Route before implementation

[C114](../research/claims/C114.md) propagates the loss of [C113](../research/claims/C113.md) via an identity dropped in an early component. Try to separate this example from the obligation at **every** representation H(T) ≤ T. Use a family of replacement operations at the cuts. Show the same linked experiment must fail after insertion for every admissible family. In particular, test whether the actual decoder in C114 still loses a value when a specific admissible pair is supplied at an inactive component.

### The general operation

Use a window with absolute height N, origin o and span m. At depth r a local level i is active when o+i+mr ≥ N. Define a semantic function Mᵣ(U) on rows. At an inactive coordinate supply a replacement at the given type, index and depth. At an active coordinate act as follows.

* At a type variable return the input unchanged.
* At ∀A.B apply the input to the actual type argument and apply Mᵣ(B) to the result.
* At B→C apply the input to the transformed argument Mᵣ₊₁(B)(x) and apply Mᵣ(C) to the result.

Use graph abstraction in the last two cases. Changes at earlier argument coordinates can affect the output even if the current coordinate is active. Form the final intervention by taking the top from this operation at r=0 and leaving every earlier coordinate unchanged. The operation need not be denoted by a closed System F program. Check graph regularity, application equations, the separate-interval identity where the current test is active, and precisely what membership hypotheses the replacements need.

Try allowing the replacement at i to depend continuously on the previous graph being replaced, with closed output on closed input. For a fresh candidate assignment it suffices to carry top membership in the original plan at that component to membership with exchanged assignment in the opposite plan. The replacement only has to do so when inactive. A stronger sufficient hypothesis is to supply any graph passing for all assignments and plans there. Zero works. The treatment of an inactive coordinate must use the same original value that passed in the domain. For the conclusion, use the dark and bright statements for C113's plans and the same actual-row lemma. Do not assume any interval identity alone implies global equality.

### Concrete test

At C114's T = H(Y), replace just the deleted first map X→Y in the handler by a constant map returning the Church pair of bottom at B and identity at O. This is a semantic value typed in every assignment via the closed pairing map and bottom. Use bottom everywhere else. At active levels the map still returns the masked original pair. Check that no deeper occurrence is changed by the same rule. The first projection should be bottom on a deleted component, the second should be identity on **every** component. The top read should now behave as in the control decoder even when it uses the second projection. Check arbitrary widths m ≥ 1, unequal types and both decoders.

If it works, seek a forced recurrence of unsupported information under the most informative admissible replacements, or an explicit restoration that every putative split must admit. These alternatives are open.

## Correction during the calculation

The simple replacement at depth two does restore both projections there, but the next observation still uses the **capturing** decoder. The remaining mask on B enters a new first map at depth six, with codomain O. The map receives a raw pair from the encoder. Masking its output cuts off the earlier components of that pair. The decoder can capture a second time. Test the revised prediction that the loss threshold moves from 2m to 6m. The first calculation should be preserved as a separate comparison.

Now repair the deeper occurrence too. At a deleted X→O map f at depth six supply

    λx.ΛZ.(f bottom)[zero tag].

This operation on a graph is itself bottom on every passing f at that type. Apply to bottom, then use the zero tag with a bottom-only candidate. Thus the replacement is admissible even for the two plans with different leaves. On a raw input constantly returning a Church pair, however, the same replacement gives back the pair. Its type-tag argument had no effect. Test whether this keeps the second projection alive at every depth. The operation cannot be replaced by simply supplying a constant pair at O. Zero-tag specialization there would reject it.

This is why the general operation can inspect the original argument at an inactive coordinate. It can agree with a simpler one on every passing graph yet behave differently on an argument from a raw observation. A positive result would locate the type mismatch in C114, without assuming that every presentation with matching types is repairable.

## Result

The second repair works at all positive widths. [C115](../research/claims/C115.md) strengthens the requirement on every representation and separates the two decoders of C114 from this requirement.

### General statement

Use the C113 experiment at height N ≥ 1, with width m ≥ 0, and arbitrary closed T. The [rule](../formal/FrontierResearch/ReplacementValues/Operator.lean) specifies a function P(U,r,i) on graphs for every type U, number r of domains entered, and index i. The rule preserves closedness and the model's finite dependence on inputs. These conditions justify graph abstraction. Write M for the recursive operation described above and form the new row from the old row by changing only its top at N to M₀(T) of that top. The blank rule gives the C113 mask there by [agreement](../formal/FrontierResearch/ReplacementValues/Agreement.lean).

For a pair of C113 plans W, call the rule admissible at m,N if the following holds for **all** U,r,i with

    m(r + d(U)) < N     and     i + mr < N.

Here d(U) counts the maximum number of domains along a path in U. For either side b, every tree assignment σ, and every closed graph f passing the top test of U at i with Wᵢ(b),σ, the replacement P(U,r,i)(f) must pass at Wᵢ(¬b) with every address in σ complemented. This condition concerns one graph at a time. It leaves freedom on other inputs, subject to the regularity conditions. It is sufficient, and could be stronger than necessary for a particular syntax path.

[Transfer](../formal/FrontierResearch/ReplacementValues/Transfer.lean) by induction now needs no activity hypothesis. Inactive cases are the new condition. Active cases at a universal use the exchange of admissible tree assignments, with positive height guaranteed by the first inequality. At an arrow the domain row comes from the destination. At each address apply the domain induction from the complemented address, transforming the argument back toward the source. The left branch uses r+1 with the same strict bound, the result uses r. The variable case is unchanged. At an active index i ≤ m in a separate interval M is identity for any rule. This follows by the same induction because every index supplied at the next domain is active in that interval.

At the actual plans of C113 use the unchanged true-side proof on e h. Transfer the new top to the false side, leaving lower coordinates intact. The false-side test uses d, the very same fixed handler and first maps, and all the remaining applications of d. It forces **bottom for every admissible rule** whenever m d(T) < N. This needs only the closed typings e : H(T)→T and d : T→H(T). A split forces code 1 without insertion, including for the decoder extracted from the full H rule in C100. It would therefore suffice to show that some admissible rule, at some width and height in this range, can retain the nonempty result under the open inverse hypothesis.

### The control splits

Use exactly the [pair and decoders](captured-identity.md#result) with T = H(Y) and source H(B) in C114. Recall that O = ∀Z.Z, B = H(O) and Y pairs a B with an O→O. The [first rule](../formal/FrontierResearch/ReplacementValues/Pad.lean) inserts a constant map returning the pair (bottom, identity) at X→Y, depth two, and bottom elsewhere. This uses a closed pairing term applied to a passing bottom, so the result passes under all assignments.

At m ≥ 1 the first handler is active. The [first observation](../formal/FrontierResearch/ReplacementValues/Restore.lean) gives both decoders the original masked first field and the exact identity in the other field, even on earlier coordinates. That identity leaves the callback unchanged by η. At the next observation the first field itself has type B = H(O), with a new handler at depth five. The further map has type X→O at depth six. Its masking repeats the C114 capture with the cutoff 6m. [The later row](../formal/FrontierResearch/ReplacementValues/Delay.lean) equals the one from C114 with width 3m, hence the strict loss boundary. At height one only the first observation is needed.

For the [second rule](../formal/FrontierResearch/ReplacementValues/Probe.lean) also change the inactive maps X→O at depth six as proposed. If f passed, feeding bottom and then the zero tag with the bottom-only candidate forces bottom. Abstracting two constant arguments over this result is bottom by η. Thus the two rules agree pointwise **on every passing graph at a replacement site**, even apart from the constraints on r,i. The second rule is admissible whenever the first is.

But the experiment supplies a raw constant map at that site returning a Church pair. Its type argument is ignored. Applying to bottom, specializing to the zero tag and reabstracting therefore restores the very same pair at every inactive coordinate. At the active coordinates the O part of the transformation is identity. The [projection calculation](../formal/FrontierResearch/ReplacementValues/Pair.lean) checks the effect of the changed rule back at the first observation too. The second projection is still exactly identity. By [the second observation](../formal/FrontierResearch/ReplacementValues/Result.lean) the original encoded top has been returned, and all remaining observations are unchanged. At height one the first projection already suffices. At width zero the first handler is itself inactive and replaced by bottom.

| Rule at gaps | Decoder | Condition for bottom at N ≥ 1 |
| --- | --- | --- |
| Blank (C114) | uses identity | N > 2m |
| Blank (C114) | discards identity | m = 0 |
| First replacement, m ≥ 1 | uses identity | N > 6m |
| Second replacement | either | m = 0 |

All other answers in the displayed ranges are code 1. There is no assumed equality between the transformed rows of the two rules. The raw observation can distinguish them precisely through an input on which their local agreement theorem does not apply.

### Limits and next question

The rule is a semantic operation. No System F term defining it is required or claimed. The control has B ≠ T, so the experiment can supply a graph of the wrong type in a first map. The two repairs do not show that a hypothetical split H(T) ≤ T would admit a repair. The exact remaining question is whether a successful open inverse calculation can require, at a remote coordinate, information absent from **every** admissible replacement. Can one force a specific finite part of a passing input to be absent from the opposite test, and trace how it arose from the program?
