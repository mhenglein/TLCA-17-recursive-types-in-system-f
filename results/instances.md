# Checks of the program restriction

13 December 2026. [Proof commit 04b15fd](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/04b15fda08e61813cfed12105147897b5b6c3a4b) includes the [separate table control](../notes/instances.md) from [a6dfbdc](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a6dfbdc4eb5643acfff4ae2bbd0cda281bf643ba). That control is an ordinary argument. The three new Lean statements concern the finite relations proof.

A fresh clean `git clone --no-local` of the proof passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. It remained clean. The 36 exact axiom checks, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports all passed. Each of `instance_bound`, `instance_controls` and `mixed_binder_changes` uses exactly propext, Classical.choice and Quot.sound.

| File at 04b15fd | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `0c5731eb5d66af4bfd1b8210744945990a52106661d93f4584ddfb33fa764e6a` |
| [Axiom list](../formal/audit.json) | `559fdfee98fa6f099e474591a4e7879e656881636570e3777e7b33978ebe33e3` |

Tectonic rendered [the paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/f455c8a4bc1122785de410abe7b14a7bf6cb0ba8/output/pdf/one-test.pdf) with 11 pages. The first and last pages changed. Poppler found 38 link annotations, with all 33 links to files on main resolving in the checkout. The external sources and the pinned prior PDF are the same as in [the previous report](six.md). The 1999 paper's exact translation clauses remain unchecked.
