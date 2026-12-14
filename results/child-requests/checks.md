# Checks for shared arguments and nested requests

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7711124737) · [Argument](../../notes/child-requests.md) · [Review](../../reviews/child-requests.md)

* Main base `1693293a7655775f88af2cf5cae64023ace84a82`
* Combined parent `f70cb038beb0a8133678ed0653c73e7f0bdad1c6`
* Proof `1aafa7656bb32c9a273e6fee7ccc42041c8df980`
* Git tree of `formal` · `54a41f09769727eecc5b1a6ad7d57d8e4ca79879`
* Git tree of `formal/FrontierResearch/ChildRequests` · `0d4eb7e2e3781ecbadbbd4e213abcbcf7d1af242`
* [Audit.lean](Audit.lean) SHA-256 · `26079b1617a906b9a14f93ca4dcea275a3d1e4b1fd1dfde18a456706e0d7867f`
* [check.sh](check.sh) SHA-256 · `6370a0b0f946e69f6df1dcf8c1eb8e9afdcb17d5475117e1edefed1a8ed61315`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

In a clean clone with a new output directory outside it run

```sh
./results/child-requests/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/cr-repro"
```

| Check | Status | Scope |
| --- | --- | --- |
| Clean build | PASS | 583 Lake jobs |
| Axiom audit | PASS | All 318 declarations across 19 modules |
| Independent example | PASS | Private encoder output and no decoder trace at the same input |
| Fresh kernel replay | PASS | FrontierResearch.ChildRequests.Result and dependencies |

The audit follows dependencies and permits only `propext`,
`Classical.choice` and `Quot.sound`. There are no search bounds
or random seeds for these results.

## Combined imports

The following temporary CrJoint module used the same formal tree.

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
import FrontierResearch.NestedChoices.Towers
import FrontierResearch.EmptyPath.Results
import FrontierResearch.FiniteExceptions.Controls
```

The build passed with 814 Lake jobs. The nine separate audits of
RigidAnswer, BoundArguments, LinkedCalls, RuleTests, IteratorH,
HLevels, FamilyTraces, FamilyPrices and ChildRequests passed with
596, 193, 200, 221, 183, 339, 453, 435 and 318 declarations.
`lake env leanchecker --fresh CrJoint` passed. No shared import
list or audit inventory was edited.

## Compatibility check and reproduction

While replay was running, main advanced to
`479f5d4ec635c37ee95ac45ecc1943db1afb1232`. A separate local
`git merge-tree --write-tree` check with the proof commit produced
formal tree `63c6aa9b811be7bfb143273f58ca4ca6ed20fae9`. In a
scratch export of that tree, CrCurrent added these two imports
to CrJoint.

```lean
import FrontierResearch.SuccessorStep.Results
import FrontierResearch.TraceSubsets.Results
```

The combined build (837 jobs), nine audits and
`lake env leanchecker --fresh CrCurrent` passed. This check does
not alter the branch base.

In a separate clean clone at records revision
`c453eca27db291ec22f9632ab3c1d92d03966265` with unchanged formal
tree, all 35 workflow tests passed. E001 through E004 passed with
43, 84, 63 and 190 checks. Clean reproduction passed on the installed
runtimes. Its optional formal field is `NOT_RUN`. The separate Lean
checks above cover the new modules. The experiments are independent
of the proof.
