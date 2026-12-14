# Checks for branch offers

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7713298172) · [Argument](../../notes/branch-offers.md) · [Review](../../reviews/branch-offers.md)

* Main base `1693293a7655775f88af2cf5cae64023ace84a82`
* Parent `7e9eb0b4ba03b9f01ea3972bc6a7197208168767`
* Proof `6b1333b683a8f81848e047b206c53b65258ae729`
* Git tree of `formal` · `7d31a3804b33f95f72f8f932f66f19de3ec9faa5`
* Git tree of `formal/FrontierResearch/BranchOffers` · `a3ee0270d11c27d935c095baef6f231587616c7e`
* [Audit.lean](Audit.lean) SHA-256 · `f02b0309d8c6b6ded41b4915491e3ec631e43c0f0bd6e8b610ab2f8ccf9904f0`
* [check.sh](check.sh) SHA-256 · `2f1e7a4fd66c6b949f99a9364df92f1817b092f80d0b23b87e15f50dcdf90776`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and a new output directory outside it.

```sh
./results/branch-offers/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/bo-repro"
```

The audit follows dependencies and allows only `propext`,
`Classical.choice` and `Quot.sound`. It checks every declaration in
the 22 new modules. Separate examples check the H iterator, both
open exclusions at its exact type, the two full-law implications,
the interval, N(M) ≰ M and three controls on stability.

## Combined imports

Using `git merge-tree --write-tree` locally with main
`479f5d4ec635c37ee95ac45ecc1943db1afb1232` produced the formal
tree `01adaf60f86cb91a17ba64521b65ce7d1eeeff83`. A temporary
BoCurrent module in a separate export used these imports.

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
import FrontierResearch.LimitedOffers.Result
import FrontierResearch.BranchOffers.Result
import FrontierResearch.NestedChoices.Towers
import FrontierResearch.EmptyPath.Results
import FrontierResearch.FiniteExceptions.Controls
import FrontierResearch.SuccessorStep.Results
import FrontierResearch.TraceSubsets.Results
```

The joint build reused the prior compatibility build cache and
passed with 898 Lake jobs. All twelve audits of RigidAnswer,
BoundArguments, LinkedCalls, RuleTests, IteratorH, HLevels,
FamilyTraces, FamilyPrices, ChildRequests, EarlierChoice,
LimitedOffers and BranchOffers passed with 596, 193, 200, 221,
183, 339, 453, 435, 318, 276, 183 and 280 declarations. That is
3,677 declarations across 214 modules.
`lake env leanchecker --fresh BoCurrent` passed. No shared
imports, registers, workflows or audit lists changed.

## Clean proof and reproduction

In a clean clone of proof commit
`6b1333b683a8f81848e047b206c53b65258ae729` the build passed 671
Lake jobs. All 280 declarations passed the 22-module audit.
Fresh kernel replay passed for BranchOffers.Result and its imports.

In a separate clean clone of records commit
`d31aa7a5672cbabb737d7b1f8647a5b08d5c78d4`, with unchanged formal
tree, the 35 workflow tests passed. E001 through E004 passed with
43, 84, 63 and 190 checks. Clean reproduction passed using installed
runtimes. Its optional formal field was `NOT_RUN`. The separate
Lean runs above verify this proof. The experiments are independent
of the mathematical result.
