# Finite families of selector predicates

13 December 2026 · [C045](../research/claims/C045.md) · [issue 57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57)

The target is [Urzyczyn’s Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf). See [Mendler 1987, Figure 3.1, pp. 26–28](mendler.md), [Spławski and Urzyczyn 1999, §2.5](icfp99.md) and the [source comparison for closed components](components.md). The restriction to closed representations, negative safety and the selector condition are hypotheses of this exclusion. The source question makes no such demand. The full test uses the map into the carrier, the recursive call and an open argument.

[Earlier work on paired predicates and our two-selector case](mixed-selectors.md) explains the relation to Pitts's method. The proof of [Theorem 40](../notes/finite-selectors.md) uses simultaneous tests on exact type codes, a common approximation even without any visible key and a finite set inferred from the given type. Arity zero forces bottom at every free tag. The [positive option example](stream.md) supplies nonempty program types for every finite list. These results do not give a translation or decide arbitrary one-sided retractions. No priority claim is made.
