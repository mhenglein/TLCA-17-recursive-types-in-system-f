# Verification of the case-to-P construction

13 December 2026 · [proof 4f8129a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4f8129a56189b786654955d115129e0ec6110f2f) · [issue 27](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/27)

A clean `git clone --no-local` at the proof revision passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. The exact axiom inventory for all 63 declarations, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports passed. The source checkout stayed clean. The five new exports each use exactly propext, Classical.choice and Quot.sound.

| File at 4f8129a | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `8df714e2a514190507b6974ba0e96b3d8dee9813b9fe09b6f71c3e0710ef32f6` |
| [Exact axiom inventory](../formal/audit.json) | `42f874236e19e8bed5e24db7c7616affc95e5a7a27b26b7e9ca5e7cb1a81ff09` |

- `case_embedding` takes positions N,M and both open equations. `case_test` specializes to M=N and also gives falsity of T(N) under every propositional assignment. Neither supplies the case data at M=N.
- `case_control` gives both case equations at distinct N,M and verifies the resulting open embedding. It exhibits closed positions and constant sequences. The carrier types T(N),T(M) themselves are false.
- `case_successor` forces injectivity on raw values closed under entailment. It excludes s bottom from the subsets of z, so s bottom differs from bottom.
- `church_successor_control` verifies the usual Church successor's type and refutes the case assumption at that successor. It does not quantify over other successor programs.

[The 1987 specialization](../sources/stream.md) is an ordinary argument. [C021](../research/claims/C021.md) begins with the case hypothesis. No βη law has been added to System F.

Tectonic rendered the [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/51041ed2fc21135cd37cdb888dbcb9a9eaa8c1dc/output/pdf/one-test.pdf) in 22 pages. Pages 1, 3, 8, 21 and 22 were checked visually. Poppler found 92 URL annotations, including 83 links to main. All repository targets exist. The two additional external targets are the [1993 note](https://lucacardelli.name/Papers/Notes/scott2.pdf#page=2) and [Jenkins report](https://cwjnkins.github.io/assets/Je20-Comp.pdf#page=13). Both were checked on the linked pages. See [review](../reviews/stream.md).
