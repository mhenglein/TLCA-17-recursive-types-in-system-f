# Checks for limited offers

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712964684) · [Argument](../../notes/limited-offers.md) · [Review](../../reviews/limited-offers.md)

* Main base `1693293a7655775f88af2cf5cae64023ace84a82`
* Parent `ef206d062a3819855dc3fea48b21b04c29cca3f3`
* Proof `ae38eeaf3df528ac86833235e888a93e4ccfd1bb`
* Git tree of `formal` · `e419d84daa2430dfda23d20ded346b67bdf49169`
* Git tree of `formal/FrontierResearch/LimitedOffers` · `d00ba875a906476f28099245a74d6f388339e512`
* [Audit.lean](Audit.lean) SHA-256 · `54d7577e4ab2b1a76a11bcb84a5cc8f88856dc841856162bcc4267151121b912`
* [check.sh](check.sh) SHA-256 · `557b8a45b8a233344d1805201df85347fbc42cbefde5dbbdff6c3feaaae9cee3`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and a new output directory outside it.

```sh
./results/limited-offers/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/lo-repro"
```

The audit follows dependencies and allows only `propext`,
`Classical.choice` and `Quot.sound`. It checks all declarations in
the 14 new modules. Separate examples instantiate the H and F
exclusions on the package over J with arbitrary programs, check
the strict comparison and the M counterexample, and specialize
the family to seven layers. The theorem covers every natural n.

## Combined imports

A local `git merge-tree --write-tree` test with main
`479f5d4ec635c37ee95ac45ecc1943db1afb1232` produced the formal
tree `ffe251f5408925f823830011ed671de5538e47e7`. A temporary
LoCurrent module in a separate export used these imports.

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
import FrontierResearch.NestedChoices.Towers
import FrontierResearch.EmptyPath.Results
import FrontierResearch.FiniteExceptions.Controls
import FrontierResearch.SuccessorStep.Results
import FrontierResearch.TraceSubsets.Results
```

The combined build passed with 876 Lake jobs. The eleven audits of
RigidAnswer, BoundArguments, LinkedCalls, RuleTests, IteratorH,
HLevels, FamilyTraces, FamilyPrices, ChildRequests, EarlierChoice and LimitedOffers
passed with 596, 193, 200, 221, 183, 339, 453, 435, 318, 276 and 183
declarations. `lake env leanchecker --fresh LoCurrent` passed.
Shared imports, indexes and audit inventories were unchanged.

## Clean proof and reproduction

In a clean clone of the proof commit the build passed 649 Lake jobs.
The audit passed with 183 declarations in 14 modules and fresh
kernel replay passed for the result and its imports.

The separate clean clone at records commit
`fc2940d875e41b2e6edbe2f3490afe5386f1ee4e` had the same formal tree.
All 35 workflow tests and E001 through E004 passed with 43, 84, 63
and 190 experiment checks respectively. Clean reproduction passed
with installed runtimes. The optional formal field was `NOT_RUN`.
The separate Lean checks above cover this proof. No experiment
result is a premise of the proof.
