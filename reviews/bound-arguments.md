# Readback of the bound argument condition

14 December 2026 · [issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106) · proof `a62710e8c4ccadfa0c1b0bc36ca13eceb7c5426b`

**Result.** The new test constrains a constructor in a prescribed form. It can eliminate an entire class of constructors for a closed carrier returning its first type variable. The only disjunction left in [Together](../formal/FrontierResearch/BoundArguments/Together.lean) is a proper match in the recursor. With no proper closed subtree, even that escape is absent. The test does not cover every constructor.

## Independent checks

Two read-only agent reviews checked the first proof at `59e20f9` and its refinement at `fc20170`. The second revision is the one retained in the proof. The first review followed the two membership readings through substitution, the spike choice, and the two conclusions of [Typing](../formal/FrontierResearch/BoundArguments/Typing.lean). The second followed the syntax, the prefix test and the step from constructor membership to the required call. Neither found a direction error. These are internal checks.

* **Quantifier direction.** P implies the ordinary test. The ordinary test implies Q. Therefore choosing Q(A) at an instantiation works for a neutral head. Using P(A) alone would lose the spike witness. Under a type binder, the insertion index increases and A is lifted. Both substitutions use the same legal tag.
* **Scope of the two counts.** The marked term and type indices are independent. Both start at zero after stripping the prefix. Neither a binder in the outer prefix nor a carrier pattern in an unrelated argument can by itself make a later ordinary call count. The term input is last in the list of variables. It is evaluated at bottom and may be passed unexpanded. The other variables are checked by the two membership tests.
* **Failure transfer.** The initial arrow arguments retain their original meaning. Only the universal choices on the result path need a spare label. The critical difference from the failed inference in [C032](../research/claims/C032.md) is that no arbitrary higher-order input is moved to the restricted policy.
* **Conversion.** The closed typing hypotheses make the weakening of both programs disappear. Congruence converts the recursive call on both sides, with the original free step and input. The two required occurrences are properties of the same chosen terms. There is no claim that an occurrence survives unchanged through conversion.
* **Control.** [Example](../formal/FrontierResearch/BoundArguments/Example.lean) proves the marked call in C032's constructor and its absence in the new one. Both use the same iterator. The carrier is already excluded by [C033](../research/claims/C033.md). At [TwoMaps](../formal/FrontierResearch/BoundArguments/TwoMaps.lean), the domain X→B prevents the direct-input condition at B for every width. The separate full recursor ignores its step. Only the iterator satisfies the positive computation tested here.

## Limits

[Form](../formal/FrontierResearch/BoundArguments/Syntax.lean) is evidence supplied to the Lean theorem. The ordinary discussion of long forms in the [proof note](../notes/bound-arguments.md) is outside the Lean dependency chain. Neither markedness nor its absence is asserted invariant under η. A marked call can occur in a subterm that evaluation ignores. Detecting it gives no constructor or recursor. These checks support the stated necessary condition and the two controls. They do not settle the [original question](../research/problem.md) or establish novelty.

[Validation and replay](../results/bound-arguments/checks.md)
