# Checks for prices on families of traces

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7709961310) · [Argument](../../notes/family-prices.md) · [Review](../../reviews/family-prices.md)

* Main base `4fa7c9940f6b89be36282acfc7905187466924f7`
* FamilyTraces parent `7512f60ea7caa787e821fcef10830bc0084e903e`
* Proof `e73ff421070b5c61122e5da7ef44954d94d8e7a6`
* Git tree of `formal/FrontierResearch/FamilyPrices` · `812657652584fdbcbe65de16f3bd0cfc74b817c2`
* [Audit.lean](Audit.lean) SHA-256 at proof · `d4d9242e1c02b163e684713634982debd43a20dd6400a76c681d4dbacf6a5599`
* Final audit with separate collision example · `7b95141425293e96f284dc4a35425f50cc1aa958bbf78a0f039206a1e963a434`
* [check.sh](check.sh) SHA-256 · `463dc970e9e82877bce9683092d6324a087847d06f700371f5b946aef3f0d0ec`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and an unused output directory outside it.

```sh
./results/family-prices/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/fp-repro"
```

| Check | Status | Scope |
| --- | --- | --- |
| Clean Lean build | PASS | FrontierResearch.FamilyPrices.Result, 450 Lake jobs |
| Axiom audit | PASS | 435 declarations in all 28 FamilyPrices modules |
| Fresh kernel replay | PASS | Result and imports |
| Separate collision example | PASS | Final audit via lake env lean on the same formal tree |

The audit follows each declaration's dependencies. Only
`propext`, `Classical.choice` and `Quot.sound` are accepted.
The final example checks the consequence of C117 for this particular
encoder and decoder using only a single trace and another table entry.

## Combined imports

Local test merge `e9d2e67bd7f2c154d067560ea09bc5500599d1ee`
combines the proof with `1316815504e76d4b74d4fcab666699d36a429bfe`
and main `1693293a7655775f88af2cf5cae64023ace84a82`.
The formal tree is `b530805e9339effc15027a9af670486a134e4c7e`.
A temporary FpJoint module used exactly these imports.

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
import FrontierResearch.NestedChoices.Towers
import FrontierResearch.EmptyPath.Results
import FrontierResearch.FiniteExceptions.Controls
```

The joint build passed with 795 Lake jobs. The eight audits of
RigidAnswer, BoundArguments, LinkedCalls, RuleTests, IteratorH,
HLevels, FamilyTraces and FamilyPrices passed with 596, 193, 200,
221, 183, 339, 453 and 435 declarations respectively. The joint
module passed `lake env leanchecker --fresh FpJoint`. The combined
test used the audit at the proof revision. Shared import files and
audit inventories were unchanged.

## Repository checks

At records commit `2b3a8cea809c5298adce2f4a3c25fad8577bfb0d`,
with unchanged formal tree `fa40d45e15ef0b26874468dd72d144f4cbe28a96`,
a clean clone passed all 35 workflow tests and E001 through E004
with 43, 84, 63 and 190 checks respectively. Clean reproduction
passed on the installed runtimes. Its optional formal field is
`NOT_RUN`. The Lean checks above run separately and include these
unregistered modules. The four experiments are independent of the
proof.
