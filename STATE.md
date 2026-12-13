# Current research state

**Partial negative result.** [Theorem 2](output/pdf/one-test.pdf) excludes every carrier whose positive universal binders lie on its right spine. The appendix also excludes [a family of nested callbacks](research/claims/C005.md), [a positive occurrence of the answer parameter](research/claims/C006.md) and [a closed callback type](research/claims/C007.md). The [original question](research/problem.md) remains open here.

## What passed

- [C002](research/claims/C002.md) derives the proposed embedding directly from one Mendler R computation. [C001](research/claims/C001.md) obtains a proper self-retraction.
- [C003](research/claims/C003.md) rules out the embedding on the stated class. [C004](research/claims/C004.md) refutes extending the unchanged support lemma.
- [Evidence](results/lean-milestone.md) names the exact proof commit, fresh replay, the first eleven declarations and review limits. These are local results. No novelty or external acceptance is claimed.

## Remaining gap

Eliminate the cases with a positive universal below two or more arrow domains, or find a construction. One remaining test is T = ∀A. ((∀B. B → B) → A) → A. The proof for the closed type with B → A uses invariance of the callback input at a fixed answer relation. B → B tests its own output at B. This breaks the invariance step. A general negative answer must exclude all finite carriers, not just this case.

## Ownership

[The next replay](results/stages.md) covers thirteen declarations. The checked attempts on branches codex/tlca-17-{sources,split,pure,mendler,tags,nested} are recorded in [the index](research/INDEX.md). Their individual writer assignments are released to the integrator. [Issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) tracks the missing primary text. The source and task records are specific to this repository.

[Issue 7](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/7) uses two stages of tag availability and typing of C to exclude the original boundary example. Its branch was codex/tlca-17-worlds at base e3502c5, session 17-G.

[Issue 8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/8) uses a four-place relation on answer bits. Session 17-H used codex/tlca-17-lattice at base 35ed33d. [Verification](results/four.md) covers fifteen public declarations. The completed writer assignments for issues 7 and 8 are released to the integrator.

[Issue 9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/9) generalizes the four-input typing rule and checks the closed answer type. Session 17-I used codex/tlca-17-binder at base a878ba2. [Evidence](results/binder.md) covers seventeen public declarations. The writer releases these paths to the integrator.
