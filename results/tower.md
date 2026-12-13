# Checks for all finite layers

13 December 2026 · [issue 34](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/34) · [claim](../research/claims/C028.md) · [review](../reviews/tower.md)

A clean `git clone --no-local` at [2332a09](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2332a0934e3ff211e6400affffc454b9c827bdd4) passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 95 exact declaration audits, project kernel replay and fresh replay of the root and all imports passed. The checkout remained clean.

| Formal file at 2332a09 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `2ec4a4054bed166783b5284f622e8ae8627a8e51dde7d9a8965950b724c0bd72` |
| [Exact axiom lists](../formal/audit.json) | `1913de0a62391d1c410e0a8db4b2ce5b5433942a761af7c0288820c5a85455cb` |

Each new export uses exactly propext, Classical.choice and Quot.sound.

- `tower_layers` gives both typed programs, open recovery and the extra reconstruction equation for the induction.
- `tower_rank` supplies a seed and refutes strict growth for an arbitrary monotone natural rank at any given action.
- `tower_scott` checks the map hypotheses at G without external premises.
- `tower_example` uses I with a constant map back, checks failure of the seed inverse, exact path counts and inhabited embeddings at every depth.
- `tower_loss` shows the first projection cannot reconstruct a variable at the iterator.
- `tower_no_decoder` rules out all left inverses for this G constructor and any closed leaf type.

Tectonic produced a [36-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/22642dc0f7f1e5e435b7e458347df27c3dd5f2e2/output/pdf/one-test.pdf#page=35) without warnings. Pages 1, 35 and 36 were inspected visually. All 152 internal PDF annotations and eleven new Lean references resolve in this tree. The ten external targets are unchanged from the [previous check](packing.md). The documentation revision leaves all formal inputs unchanged.

Manuscript SHA-256 `742751a0f3f732582a7069e3b2f2856c4861a0b5cde799c888015d7cb419a354`. PDF SHA-256 `7486e185c3c8026e5d0714d69c7e0ffaf3881c77ededd5a51a48524cd0003b12`.
