# Checks for earlier choices

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712073102) · [Argument](../../notes/earlier-choice.md) · [Review](../../reviews/earlier-choice.md)

* Main base `1693293a7655775f88af2cf5cae64023ace84a82`
* Parent `e61275b61f9d8abf6fb65f89eb80097aa3014624`
* Proof `4b8616a39098cc28078abd89ecd69a0ec44fc555`
* Git tree of `formal` · `92e3a8b5d3227d631ebf6759cfa986ff17c18570`
* Git tree of `formal/FrontierResearch/EarlierChoice` · `f7325db2b161f1769e0b58f12b7cacf03776bf1a`
* [Audit.lean](Audit.lean) SHA-256 · `5bc3ae06edee05aa3d08130d140086d449dec0b1d9f977c403b777ab36f1c893`
* [check.sh](check.sh) SHA-256 · `3ab288fce2ab55849c0b50ee9012e4d45f6d6d5d235f08cc5ebf56c65f564ec1`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and a new output directory outside it.

```sh
./results/earlier-choice/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/ec-repro"
```

The audit follows dependencies and allows only `propext`,
`Classical.choice` and `Quot.sound`. It checks all declarations in
the 25 new modules. Separate examples instantiate the result at the
previous constructor and verify that the F exclusions at both
iterators have no assumption on the constructor. The formal results
use no bounded search.

## Clean proof

In a clean clone at the proof revision the build passed all 611
Lake jobs. The audit passed for 276 declarations in 25 modules.
The fresh kernel replay of `FrontierResearch.EarlierChoice.Result`
and its imports passed.

## Combined imports

A local `git merge-tree --write-tree` test with main
`479f5d4ec635c37ee95ac45ecc1943db1afb1232` produced the formal
tree `390c9014787d7d6042d803b2b1130055d267478a`. A temporary
EcCurrent module in a separate export used these imports.

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.LinkedCalls.Control
import FrontierResearch.RuleTests.Operators
import FrontierResearch.HLevels.Result
import FrontierResearch.ChoiceUnions.Results
import FrontierResearch.BinderPrices.Results
import FrontierResearch.PairedTraces.Survive
import FrontierResearch.FamilyTraces.Result
import FrontierResearch.FamilyPrices.Result
import FrontierResearch.ChildRequests.Result
import FrontierResearch.EarlierChoice.Result
import FrontierResearch.NestedChoices.Towers
import FrontierResearch.EmptyPath.Results
import FrontierResearch.FiniteExceptions.Controls
import FrontierResearch.SuccessorStep.Results
import FrontierResearch.TraceSubsets.Results
```

The combined build passed with 862 Lake jobs. The ten audits of
RigidAnswer, BoundArguments, LinkedCalls, RuleTests, IteratorH,
HLevels, FamilyTraces, FamilyPrices, ChildRequests and EarlierChoice
passed with 596, 193, 200, 221, 183, 339, 453, 435, 318 and 276
declarations. `lake env leanchecker --fresh EcCurrent` passed.
Shared imports, indexes and audit inventories were unchanged.

## Reproduction

In a clean clone at records revision
`cb7f02fd6dd228d6534f489c056c80281cd69a83`, with the same formal
tree, all 35 workflow tests passed. E001 through E004 passed with
43, 84, 63 and 190 checks. Clean reproduction passed with the
installed runtimes. The optional formal field was `NOT_RUN`.
The separate build, audit and kernel replay above cover the Lean
proof. None of the four experiments is used as a proof premise.
