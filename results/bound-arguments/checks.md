# Checks for bound type arguments

14 December 2026 · [argument](../../notes/bound-arguments.md) · [readback](../../reviews/bound-arguments.md)

* Main base `fb6385c68fda855f55f106c39b45576b3e530153`
* Proof commit `a62710e8c4ccadfa0c1b0bc36ca13eceb7c5426b`
* Git tree of `formal/FrontierResearch/BoundArguments` · `fef2cf0d7648bf2b04d4c08914d66404df303f1c`
* [Audit.lean](Audit.lean) SHA-256 `51db8ddf3ccc7dfc23983acc10a74c8b720958982f18871705861fe35a676c0e`
* [check.sh](check.sh) SHA-256 `f756015ef40bf40fc754a8ff2a39629b6a02d73afeba79cc2ec2fbb51d4efa9d`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Run at the root of a clean clone with a new output path outside the repository.

```sh
./results/bound-arguments/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/bound-arguments-reproduction"
```

| Test | Status | Coverage |
| --- | --- | --- |
| Fresh build of FrontierResearch.BoundArguments.Together | PASS | 188 Lake jobs, two Lean threads |
| Axiom audit | PASS | 193 declarations in 9 new modules, including transitive dependencies in the axiom check |
| Fresh kernel replay | PASS | Together and imports |
| Repository checks | PASS | 35 tests |
| E001 to E004 | PASS | 43, 84, 63 and 190 checks respectively |
| Fresh committed source reproduction | PASS | Installed tools, all four experiments |
| Shared formal inventory in the Python receipt | NOT_RUN | The separate shell script checks the new roots |

The audit compared the nine module names with all nine source files. Only `propext`, `Classical.choice` and `Quot.sound` were permitted. The deterministic experiment timeouts were 60 seconds each. Contractions and bounds were 615/20000, 1528/20000, 1051/20000 and 6239/100000. E002 to E004 recorded 47087/100000, 30122/100000 and 177046/1000000 untyped visits. These are regression checks. No bounded search is used to infer nonexistence.

## Combined local test

Local test merge `3ddc88c3611e50479c3cdd28b33302c7bf0aa744` included the proof commit above, the main base and the earlier issue 106 contribution at `8459ae43e4e300ae10d7a480b673b1512229ab38`. Both roots built together in 248 Lake jobs. Separate audits counted 596 and 193 declarations. Each proof tree hash remained identical to its individual test.

An initial two-root invocation failed because Lean 4.33.1 accepts a single module with `leanchecker --fresh`. A temporary module importing both roots passed fresh kernel replay. Its entire import list was

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.BoundArguments.Together
```

Neither contribution needs a change to the other. The shared import root, audit and generated records remain with the integrator.
