# Checks for the rule tests

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7705360433) · [Proof](../../notes/rule-tests.md) · [Review](../../reviews/rule-tests.md)

* Main base `ba6946c62218a08819a0ed4b24407d47b4afc8ae`
* Reviewed Lean revision `e6523cf66dc620ec3b15508b91bef8783cec2b9b`
* Clean replay with audit files `a05db76a0faeec87cb5b6000f2b7063051c5f9cb`
* Git tree of `formal/FrontierResearch/RuleTests` · `87c970ecd351c1eb355ecc42d3c5ebb5d98fa603`
* [Audit.lean](Audit.lean) SHA-256 `1a5d16f07473524318a122289b861458c5316d15d3d3cdb31446dcb597bd4d74`
* [check.sh](check.sh) SHA-256 `14742709328984206a4f09d995fe36bb9dc22749306bf54a313e09e9291af776`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and an unused output path outside it.

```sh
./results/rule-tests/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/rules-repro"
```

| Test | Status | Coverage |
| --- | --- | --- |
| Clean Lean build | PASS | FrontierResearch.RuleTests.Operators, 392 Lake jobs |
| Axiom audit | PASS | 221 declarations in nine new modules |
| Fresh kernel replay | PASS | Operators and imports |
| Repository checks | PASS | 35 tests |
| E001 to E004 | PASS | 43, 84, 63 and 190 checks |
| Clean committed source reproduction | PASS | Four experiments with installed tools |

The audit checks the transitive axiom sets against `propext`,
`Classical.choice` and `Quot.sound`. The Python commands report
`formal: NOT_RUN`. The first command runs the Lean checks independently.
The shared proof inventory and root are unchanged. No random sampling
enters the proof.

## Combined import test

Local merge `27f9440877cac10a13b6a514062f933e7985d90e` combines the
audited revision with the three earlier [issue 106 contributions](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7705055278).
They are independent of RuleTests. The build took 438 Lake jobs.
The four audits covered 596, 193, 200 and 221 declarations in
RigidAnswer, BoundArguments, LinkedCalls and RuleTests, respectively.
Fresh kernel replay passed for a temporary module importing the
following roots. LinkedCalls also imports BoundArguments.

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.LinkedCalls.Control
import FrontierResearch.RuleTests.Operators
```

The checked RuleTests tree and audit scripts are identical on both
revisions. These scoped checks leave integration into the shared proof
inventory and a full root replay to the repository integrator.
