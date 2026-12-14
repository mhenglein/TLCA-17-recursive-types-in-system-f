# Standalone proof check for issue 106

14 December 2026. The [argument](../../notes/rigid-answer.md) is a local contribution to an open problem. [Readback](../../reviews/rigid-answer.md) explains the scope.

* Source base `4b208dd1e6cd7df44d86dfddaa17401937cf410a`
* Proof revision `7c9889afdd039a7acaf1f2d880fca86c6316bde5`
* Git tree of `formal/FrontierResearch/RigidAnswer` at this revision `d5f8b654586975724c235908b12843d023b45f73`
* [Audit.lean](Audit.lean) SHA-256 `9adf069bf30fba649699ee54d72c67d3a91237b04bdb96d0a701b551e0378ee6`
* [check.sh](check.sh) SHA-256 `477242d43b028a0f083b630c866330fc9ad9f9b53050b879b69e1568de21499a`
* macOS 15.7.9, arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

## Replay

Start in a clean clone of the proof revision, with the pinned Lean toolchain installed. Choose a new output path outside the clone.

```sh
./results/rigid-answer/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/rigid-answer-reproduction"
```

The shell script sets `LEAN_NUM_THREADS=1` and runs these commands from `formal/`.

```sh
lean --version
lake build FrontierResearch.RigidAnswer.Control
lake env lean ../results/rigid-answer/Audit.lean
lake env leanchecker --fresh FrontierResearch.RigidAnswer.Control
```

## Observed results

| Scope | Result |
| --- | --- |
| Fresh clone, proof revision, build of Control and imports | PASS |
| Transitive axiom collection for 596 declarations in all 26 new modules | PASS. Only `propext`, `Classical.choice`, `Quot.sound` allowed |
| Fresh kernel replay of Control and imports | PASS |
| Repository checks and 35 tests | PASS |
| Clean source reproduction on installed runtimes | PASS |
| Shared formal inventory in the Python receipt | NOT_RUN |

The standalone check is separate. The shared import root and inventory are outside this issue's scope. The audit visits all imported modules in the new directory by namespace prefix. It fails on a missing module count, an empty inventory or any unapproved axiom. It also prints individual axiom lists for the main declarations.

All four registered acceptance experiments passed under the existing deterministic configuration. Each had a 60 second timeout. Counts are observations about the regression suite, with no implication for unbounded terms.

| Experiment | Checks | Contractions / limit | Untyped visits / limit |
| --- | ---: | ---: | ---: |
| E001 | 43 | 615 / 20000 | n/a |
| E002 | 84 | 1528 / 20000 | 47087 / 100000 |
| E003 | 63 | 1051 / 20000 | 30122 / 100000 |
| E004 | 190 | 6239 / 100000 | 177046 / 1000000 |

## Compatibility check

The separate test merge `e2c31ad5c375ed5d91b3a687a8dca54c64bc025d` had parents `fb6385c68fda855f55f106c39b45576b3e530153` (main) and the proof revision above. The standalone script passed again from a fresh clone. All 26 names in the audit matched the complete list of new Lean files. The proof tree hash remained identical. This was a local check, with no update to main or to the shared audit.
