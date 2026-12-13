# Checks for one Scott computation

13 December 2026 · [issue 31](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/31) · [claim](../research/claims/C025.md) · [review](../reviews/scott.md)

From a fresh `git clone --no-local`, `LEAN_NUM_THREADS=2 ./formal/check.sh` passed at [0533cf5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0533cf51461fbeb196e690f1794726a7729deacc) with Lean 4.33.1, 78 exact audits and both replays. After the extra reverse retraction, the same clean checkout advanced by fast-forward to [921e301](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/921e301b825dd0b2ad120815413d0c41279911dd). The same command passed with all 79 audits, project kernel replay and fresh replay of the root and all imports. It reused the unchanged build dependencies. The checkout stayed clean.

| Formal file at 921e301 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `10a8a97d6a6da54acb4288c59beb2b887caeba1e6bd7d02fa4fec8f5c5c99063` |
| [Exact axiom lists](../formal/audit.json) | `4955ef64a7eea0d3d7ac1d83316db8eb71e2fd7d4e7c6dd2a7e58f9bdb709fa2` |

The six new exports each use propext, Classical.choice and Quot.sound, with no additional axioms.

- `scott_from_mendler` derives the full embedding and case test at E. `no_scott_rule` applies the three earlier exclusions.
- `scott_predecessor` gives a left inverse on N and failure in the reverse direction. `scott_reflects` covers the two directions of the binary tests.
- `scott_mutual` uses a different pair of maps to go the other way between the types.
- `scott_controls` bundles the unequal-type example with a function fixing both constructors yet failing on a variable.

Tectonic produced a [30-page paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/81c998deae54d9c0382dbdb2c66ecbd30b845de2/output/pdf/one-test.pdf#page=30) without warnings. Pages 1, 22 and 30 were inspected visually. All 119 internal URL annotations and six new declaration references resolve in this tree. Nine external targets are unchanged from the [last check](continuation.md). The additional [TLCA 21 PDF](https://tlca.di.unito.it/opltlca/problem21.pdf) was opened and checked on p. 1. The documentation revision leaves the formal inputs unchanged.

Manuscript SHA-256 `27e12140d06d93dd8307d3f1ebdbfab0df42a900bed2ad677ff6d55ace4f5368`. PDF SHA-256 `9be488bad3bc72df2e7694f72435525f2e6f47148a378a1d7d2dd05f58520e43`.
