# Review of the fixed-target construction

13 December 2026 · [issue 33](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/33) · [proof d280ae3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d280ae35e711eab099a0051a223e2c823c8f0264)

## Reconstruction without Lean

A fresh reader started with the two TLCA problems and Régnier and Urzyczyn §5. From the manuscript `0779601` the reader reconstructed both programs, the continuation pair used to prepend an entry, the agreement test and the two eta steps recovering the input. The reader reduced the two-argument example, confirmed the count of binders and leaves, and found no fatal flaw. In particular numeral iteration is an external induction indexed by a natural number. It imposes no induction principle on arbitrary terms of the Church type.

The reader required explicit weakening in the formal agreement predicate. [Agree](../formal/FrontierResearch/Packing/Agree.lean) quantifies over the number k of fresh type and term binder pairs. In the recursive call `plus` and `agreeTail` use k+1. The final paper spells this out and checks the three eta side conditions.

## Independent formal and source reading

A different reader checked definitions and proofs at d280ae3, starting from the source. The typed maps have empty contexts. The reader inspected the shifts across B,b, cancellation in `delivered`, numeral computation, finite agreement, the proof by induction, all counts and the reverse implication using C003. The reader's static verdict was positive. The clean verification is the integrator's [separate run](../results/packing.md).

The reader flagged that conversion is raw. The eta constructors encode freshness by lifting the function under the new binder, while intermediate typing is not a separate premise of raw `Conv`. In the positive proof the sequence variable is fresh for the smaller encoder applied to the remaining word. Then b is fresh for x[B] and B is fresh for x and its type. This gives the corresponding typed reductions. The empty answer control is a negative result even in raw conversion.

## Attribution and limits

The mathematical reader asked that allowing arbitrary ξ in Example 5.1 be called a generalization, since the authors give a specific simple arrow expression there. A third, independent source reader suggested instead substituting I for every free atom of the actual example. The integrator checked the counts and reduction for both variants in the [source note](../sources/packing.md). Neither calculation is attributed to the original authors as a statement about binders.

All readers agreed that the literal count fails, including for closed inhabited types. The unnumbered source suggestion admits some uncertainty of interpretation. An injection of every source binder into the static set of target binders is impossible here even with extra structural requirements. A comparison restricted to fewer source positions or allowing repeated target uses is a different question. No reader identified a solution of TLCA 17 or a refutation of either numbered conjecture about mutual retractions.
