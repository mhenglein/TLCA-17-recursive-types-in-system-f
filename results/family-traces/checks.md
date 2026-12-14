# Checks for simultaneous traces

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7708895176) · [Argument](../../notes/family-traces.md) · [Review](../../reviews/family-traces.md)

* Main base `4fa7c9940f6b89be36282acfc7905187466924f7`
* Proof and checks `04de5fcfbac30f32cea639b97dc18e3e9b78bb6a`
* Repository checks and clean reproduction `5ba0b32d472d5113c9b4720f9eeced2a9e18f3d1`, same proof tree
* Git tree of `formal/FrontierResearch/FamilyTraces` · `ea8777a1ac26f29733473c17c101cbc5f17f0124`
* [Audit.lean](Audit.lean) SHA-256 `e72838367e881d29833c62b52a2b46a95cc2611aba27301b0ad010eecda2d983`
* [check.sh](check.sh) SHA-256 `fca1a36dd61d8d69c44025a1e68a8a2c6b410e9bf4290fef3b6c9d7cd9c82841`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Run in a fresh clone. Use an unused output directory outside it.

```sh
./results/family-traces/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/ft-repro"
```

| Test | Status | Coverage |
| --- | --- | --- |
| Clean Lean build | PASS | FrontierResearch.FamilyTraces.Result, 422 Lake jobs |
| Axiom audit | PASS | 453 declarations across all 24 new modules |
| Fresh kernel replay | PASS | Result and imports |
| Repository tests | PASS | 35 tests |
| E001 through E004 | PASS | 43, 84, 63 and 190 checks respectively |
| Reproduction | PASS | All four experiments in a clean checkout using installed runtimes |

The axiom audit follows each declaration's dependencies and allows
only `propext`, `Classical.choice` and `Quot.sound`. The script
runs `lake env leanchecker --fresh` separately. The Python experiment
harness reports `NOT_RUN` for its formal step. The clean Lean run
above is separate. None of the four experiments is a proof premise.

## Combined local imports

Local review merge `ba3190a9c3f5f07a74f840f74a0c2f4e6b76d05e`
combines the proof revision with `b9de798e535f36c357a5963b717913e798904378`,
the six earlier local contributions and the same main. The temporary
test module imported all these roots.

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.LinkedCalls.Control
import FrontierResearch.RuleTests.Operators
import FrontierResearch.HLevels.Result
import FrontierResearch.ChoiceUnions.Results
import FrontierResearch.BinderPrices.Results
import FrontierResearch.PairedTraces.Survive
import FrontierResearch.FamilyTraces.Result
```

PASS for the eight roots in one build, 731 Lake jobs. All seven
declaration audits passed. The counts in RigidAnswer, BoundArguments,
LinkedCalls, RuleTests, IteratorH, HLevels and FamilyTraces were
596, 193, 200, 221, 183, 339 and 453 respectively. The joint module
passed fresh kernel replay. No shared import file was changed.
