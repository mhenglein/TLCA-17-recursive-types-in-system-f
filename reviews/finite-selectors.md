# Review of the arbitrary-arity exclusion

13 December 2026 · [C045](../research/claims/C045.md) · [issue 57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57) · [submitted proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/aeb450b048cda04c93fee6cfa046313eb4097e5f/notes/finite-selectors.md)

## First reading

An independent internal reader started with the [original question](https://tlca.di.unito.it/opltlca/problem17.pdf) and the mathematical argument, without opening Lean. The reader distinguished the number of arguments s from the restricted tag index j, reconstructed the common part at a partial tag and checked the inhabited M example. The initial verdict was conditional. Recovery looked plausible, and five details needed clarification.

1. **Which list?** The proof now lists every arity of a proper closed subtree. All indices below the carrier size also include its own arity if it is a selector. For a listed root, the earlier result without any closed proper subtrees applies directly.
2. **Which tags?** The typing test uses exact structural codes of closed types and separate candidates. A cut is a function on raw semantic inputs. It must still recover observations at partial tags.
3. **Finite evidence.** The displayed union in Section 91 uses positive key membership. The free branch compares the syntax of the observed key with the finite list. Absence of a visible key is never a premise.
4. **The guard.** Run the same selector on the same arguments after both enlargements of a candidate. The unchanged output lies in their intersection, also with no arguments.
5. **Substitution.** Section 91 now spells out how to use Section 71 under binders and repeated variables. At a listed selector literal any compound matching it must be the literal. At a compound filling to D each proper hole gets both inclusions. A lone variable is admitted by assignment.

## Integration reading

I checked [the exact test](../formal/FrontierResearch/FiniteSelectors/Spine.lean), the fixed point and [its use](../formal/FrontierResearch/FiniteSelectors/Law.lean). The proof gives an inclusion from the upper to the lower family only on closed values. The subsequent replacement on the input side is justified because the test checks only closed arguments. The proof of the final bound uses strict size of a selector and non-increase of size down a subtree. It is independent of the constructor and the recursor. The [examples](../formal/FrontierResearch/FiniteSelectors/Programs.lean) show both typings and constructor conversions. No example supplies the recursion equation.

The word “proper” matters. I→K may be the carrier here. In (I→K)→I the same closed arrow is a proper subtree and fails the selector condition. Negative safety is also required. The [joint replay](../results/selectors.md) verifies those premises. These are internal checks. No independent external endorsement or general resolution is claimed.

## Independent Lean reading

A separate internal reader checked [22fcaa9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22fcaa9f167f2e02fa0300b1884f991b721cdff5) against the source notes. The reader confirmed that [noRule](../formal/FrontierResearch/FiniteSelectors/Law.lean#L143) requires well-scopedness at depth zero, negative safety, signed coverage and both program typings. The arity list is computed from D. The [program examples](../formal/FrontierResearch/FiniteSelectors/Programs.lean#L63) include a variable successor. The law uses raw term and type βη conversion. The model only needs soundness of that relation. The reader agreed with the conditional exclusion and found no support for removing either structural hypothesis.
