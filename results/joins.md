# Verification of the handler tests

13 December 2026 · [issue 39](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/39) · [claim](../research/claims/C033.md) · [review](../reviews/joins.md)

A fresh `git clone --no-local` at [0f65b92](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0f65b924aa08e186d476ffeb7b6fe37c4c9ea969) passed `LEAN_NUM_THREADS=2 ./formal/check.sh` using the pinned Lean 4.33.1. All 133 exact declaration audits, kernel replay and fresh replay of the root and its imports passed. The checkout stayed clean. The seven new exports each use exactly propext, Classical.choice and Quot.sound.

| Formal file at 0f65b92 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `2e6a4914a539401e8cd4a6bd54aea91c3f02b1d8710d7e1ab83b6cd715d47443` |
| [Exact axiom lists](../formal/audit.json) | `a20d6a9d2d120834c75c714dc17804691ddaeb83f19400be43bfe74d59ebbafb` |

- `joins_criterion` states the conditional impossibility for a finite positive observation on j. It requires semantic membership for w and r, permission for the tree predicate, and the observation hypotheses. It makes no assertion that every carrier supplies those hypotheses.
- `joins_constructor` verifies the large test for any c with the required typing under the structural condition, with an arbitrary value in its first disjunct. The proof uses w=c bottom.
- `joins_recursor` forces a proper match at an unsafe binder. `joins_exclusion` gives impossibility without proper closed subtrees. `joins_mixed` combines inhabited program types at the identity body, the old failure, and exclusion for every choice of programs.
- `joins_relay` checks the new carrier's shape, propositional value, both program types for the identity body, and failure for every list. `joins_no_transfer` checks the whole counterexample for arbitrarily long lists with pairwise distinct closed tags. For any other list of closed types, [one](../formal/FrontierResearch/Joins/Constructor.lean) applies directly at each private tag, with no length or distinctness hypothesis. The negative half is [fails](../formal/FrontierResearch/Joins/Failure.lean).

## Working paper

The [LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a45a8625180ceb1203823690f02b6a33326975b8/paper/one-test.tex) is the only project input to the [51-page PDF](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a45a8625180ceb1203823690f02b6a33326975b8/output/pdf/one-test.pdf#page=49). It contains the references. No separate figures, local style files or bibliography inputs are used. With Tectonic 0.17.0 and a 120-second limit, the [README command](../README.md#build-the-working-paper) reproduced the PDF byte for byte from an empty directory containing only the source and the empty output directory. The compile used the installed standard Tectonic resources. See [issue 40](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/40) for publication verification.

Tectonic reported no warning. Checked pages 1 and 48–51 visually. All 234 links into the current checkout and the 18 new Lean names resolve. The remaining ten PDF links match the previous edition. All ten returned HTTP 200 after redirects on 13 December 2026.

- Manuscript SHA-256 `9b00a54abbf6516b66da0e4f9dbf7632d53f0407fc2a6030cf495f7d5329c588`
- PDF SHA-256 `453dc761d59afc274adcaa7f9e218639164f0e157a7aa8bafcb51e8c134995ac`
