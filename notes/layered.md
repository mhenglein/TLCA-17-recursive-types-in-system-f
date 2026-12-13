# Testing the handler through a second interpretation

13 December 2026 · 17-AV · [Issue 76](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/76) · Base [e259250](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e25925061165227af795f036e8f1c172ec0e2993)

## End-to-end outline

The target is the [C069](../research/claims/C069.md) statement for [the exact live constructor](live-package.md) and every typed R. The earlier evaluator argument is independent. Use the idea of testing a fresh result type from #55 and #74 and the [recorded step](exact-step.md) from #75.

1. Interpret a term by a lower value in the ordinary tag model and an upper value in the graph model. The upper function receives both components of each argument. Check both substitutions and raw term and type η.
2. At the lower level use the full interpretation. Name each lower candidate by a type evaluated with all free variables assigned the predicate of accessible trees. Check closure under actual substitutions. An upper arrow tests every passing upper input together with every passing lower input. Each type argument has a closed structural tag and a second tag. Non-variable instances have bottom as second tag.
3. Allow a private second tag with a closed label identifying a description T. Give this choice the lower candidate T→trees. At that label every upper predicate must include each value except possibly the handler that reads a package at bottom and two identities. A probe targets just this label and second tag. Its upper result is its handler's lower value. Prove that this probe fails N.
4. At N require every upper candidate to contain the actual output on bottom or a probe. To show the output passes, at result A with lower description T put the probe for T into the hidden domain. At an indirect use the only possible failure would be equality of the lower handler to the specified reader. On constant packages this would split T→trees through T. Construct a diagonal giving an accessible tree that is its own child. Check the direct use separately.
5. Rigidity of N now permits every compound type instance. Give the upper step the recorded answer, the lower step bottom, and exclude the actual answer in the upper result predicate. Recover the exact identity and the same call by projection. A probe in the chosen domain contradicts the identity, and the true constructor output contradicts the recursive map.

Check the two components of all free arguments, applications with duplicated private names, the candidate chosen at a variable instance, an actual passing handler and a failure on the diagnostic input. This route concerns one constructor. No unrestricted carrier claim follows.
