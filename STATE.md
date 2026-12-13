# Current research state

**Partial negative result.** [Theorem 2](output/pdf/one-test.pdf) excludes every carrier whose positive universal binders lie on its right spine. The [original question](research/problem.md) remains open here.

## What passed

- [C002](research/claims/C002.md) derives the proposed embedding directly from one Mendler R computation. [C001](research/claims/C001.md) obtains a proper self-retraction.
- [C003](research/claims/C003.md) rules out the embedding on the stated class. [C004](research/claims/C004.md) refutes extending the unchanged support lemma.
- [Evidence](results/lean-milestone.md) names the exact proof commit, fresh replay, eleven declarations and review limits. These are local results. No novelty or external acceptance is claimed.

## Remaining gap

Eliminate the cases with a positive universal below two or more arrow domains, or find a construction. The first diagnostic is T = ((∀B. B → B) → A) → A. A counterexample to the proof technique is not a representation.

## Ownership

The checked attempts on branches codex/tlca-17-{sources,split,pure,mendler,tags,nested} are recorded in [the index](research/INDEX.md). Their individual writer assignments are released to the integrator. [Issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) tracks the missing primary text. The source and task records are specific to this repository.

[Issue 7](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/7) tests whether two stages of tag availability let us use the typing of C to get past this example. Its branch is codex/tlca-17-worlds at base e3502c5, session 17-G.
