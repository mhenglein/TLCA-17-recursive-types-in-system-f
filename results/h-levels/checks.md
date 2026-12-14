# Checks for mixed H levels

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7707407445) · [Argument](../../notes/h-levels.md) · [Review](../../reviews/h-levels.md)

* Base `ef4da4209127ea85e256b8159a4dc740ce148946`, a local merge of [IteratorH](../iterator-h/checks.md) with main `db10d59d581b7224e95f41c37ff241f171518be2`
* Standalone Lean proof and checks `fcc5b90cfd05ca089b25f5427a76f8d617d3acbb`
* Clean repository tests and reproduction `65cf0d554ef88fd060f8b7a75386e1c73a28bfc2`, same proof tree
* Git tree of `formal/FrontierResearch/HLevels` · `6e01530b14b20fa6602e3d21e007ea33d4dd410a`
* [Audit.lean](Audit.lean) SHA-256 `0472b59dc1a6bcd088473616b4001dd9bdaaac2e72b32e916f288ce97347ed04`
* [check.sh](check.sh) SHA-256 `891c3a432fb624e1f11ce32071627360cfcf6bbe5221564ac88f63ef326d3571`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

From a clean clone, with an unused output directory outside the clone, run

```sh
./results/h-levels/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/hl-repro"
```

| Test | Status | Coverage |
| --- | --- | --- |
| Clean Lean build | PASS | FrontierResearch.HLevels.Result, 522 Lake jobs |
| Axiom audit | PASS | 339 declarations across all 15 new modules |
| Fresh kernel replay | PASS | Result and all its imports |
| Repository tests | PASS | 35 tests |
| E001 to E004 | PASS | 43, 84, 63 and 190 checks respectively |
| Reproduction | PASS | All four experiments on a fresh copy with installed runtimes |

The audit follows each declaration's dependencies. It allows only
`propext`, `Classical.choice` and `Quot.sound`. The Python commands
list the formal check as `NOT_RUN`. The scoped shell script runs
the Lean build, axiom audit and `lake env leanchecker --fresh`
separately. The experiments are regression checks. The Lean proofs
do not assume their conclusions.

## Combined local imports

Local test merge `ff3741ed43c6e664afd7db4c0afb1617c806a8e4`
combines the proof revision with the [previous combined tree](../iterator-h/checks.md).
All six audits passed. The temporary combined module imported

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.LinkedCalls.Control
import FrontierResearch.RuleTests.Operators
import FrontierResearch.HLevels.Result
```

The imports include BoundArguments via LinkedCalls and IteratorH via
HLevels. Building the four roots passed with 577 jobs. The audits
checked 596, 193, 200, 221, 183 and 339 declarations in RigidAnswer,
BoundArguments, LinkedCalls, RuleTests, IteratorH and HLevels,
respectively. The temporary module passed fresh kernel replay.
No shared inventory, import aggregator or workflow was edited.
A repository-wide import update is outside this local test.

### With C122 to C124

The local review merge `69fc3dc0bdc95611f3eaf5f4836b8c1113bda0a6`
includes main `4fa7c9940f6b89be36282acfc7905187466924f7`, all
six contributions and the three new research roots from main.

```lean
import FrontierResearch.ChoiceUnions.Results
import FrontierResearch.BinderPrices.Results
import FrontierResearch.PairedTraces.Survive
```

Building the seven roots together passed with 707 jobs. The six
audits matched the counts above. A single temporary module with all
seven imports passed fresh kernel replay.

## Check history

The earlier core at `c97aa14d41c643daa41b37c9a046372d5f47b0be`
passed the clean build, audit of 289 declarations, kernel replay,
repository checks and reproduction. The second encoder added three
modules. At the proof revision above the Python gate failed on a
local link to the uncommitted review file before running experiments.
The next documentation revision added both missing records.
The repository tests and reproduction then passed from a clean clone.
Only these check results changed afterwards.
