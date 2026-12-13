# Current research state

**Partial negative result.** [Theorem 2](output/pdf/one-test.pdf) excludes every carrier where every positive universal off its right spine returns its own variable. The appendix also excludes [a family of nested callbacks](research/claims/C005.md), [a positive occurrence of the answer parameter](research/claims/C006.md) and [a family of closed callback types](research/claims/C009.md). The [original question](research/problem.md) remains open here.

## What passed

- [C002](research/claims/C002.md) derives the proposed embedding directly from one Mendler R computation. [C001](research/claims/C001.md) obtains a proper self-retraction.
- [C008](research/claims/C008.md) strengthens [C003](research/claims/C003.md). [C004](research/claims/C004.md) still refutes extending the unchanged support lemma.
- [Evidence](results/lean-milestone.md) names the exact proof commit, fresh replay, the first eleven declarations and review limits. These are local results. No novelty or external acceptance is claimed.

## Remaining gap

Any remaining carrier must be false under all propositional assignments by [C011](research/claims/C011.md). It must also have a positive quantifier below at least two arrow domains that ends at a different variable. The [combined conversion restrictions](formal/FrontierResearch.lean) exclude further families.

One open example here is T = ∀A. ((P((A → A) → A) → A) → A). It is false at the choice A = false, and the function inside P differs from the bare answer in C009. The [composition example](research/claims/C010.md) cautions against bounding all semantic callbacks. The next attack is to use a property of the proposed encoder or decoder under the full recursor law. A result for one more candidate would still leave arbitrary T.

## Ownership

[The next replay](results/stages.md) covers thirteen declarations. The checked attempts on branches codex/tlca-17-{sources,split,pure,mendler,tags,nested} are recorded in [the index](research/INDEX.md). Their individual writer assignments are released to the integrator. [Issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) tracks the missing primary text. The source and task records are specific to this repository.

[Issue 7](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/7) uses two stages of tag availability and typing of C to exclude the original boundary example. Its branch was codex/tlca-17-worlds at base e3502c5, session 17-G.

[Issue 8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/8) uses a four-place relation on answer bits. Session 17-H used codex/tlca-17-lattice at base 35ed33d. [Verification](results/four.md) covers fifteen public declarations. The completed writer assignments for issues 7 and 8 are released to the integrator.

[Issue 9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/9) generalizes the four-input typing rule and checks the closed answer type. Session 17-I used codex/tlca-17-binder at base a878ba2. [Evidence](results/binder.md) covers seventeen public declarations. The writer releases these paths to the integrator.

[Issue 10](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/10) widens the main theorem. Session 17-J used codex/tlca-17-return at base 4c54d46, then integrated ab1bdd0. [Checks](results/returning.md) cover nineteen declarations. The writer releases these paths to the integrator.

[Issue 11](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/11) proves a family result for every finite word length. Session 17-K used codex/tlca-17-tuples at base 0c307f5. [Verification](results/tuples.md) covers twenty-two declarations. The writer releases these paths to the integrator.

[Issue 12](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/12) tests composition. Session 17-L used codex/tlca-17-chain at base 1b17fae, incorporating 161284a. [Checks](results/chain.md) cover twenty-three declarations. The writer releases these paths to the integrator.

[Issue 13](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/13) applies the recursor type. Session 17-M used codex/tlca-17-truth at base fd43d5e. [Checks](results/truth.md) cover twenty-six declarations. The writer releases these paths to the integrator.
