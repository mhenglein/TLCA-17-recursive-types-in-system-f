# Checks for the H iterator carrier

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7706255787) · [Argument](../../notes/iterator-h.md) · [Review](../../reviews/iterator-h.md)

* Base `ba6946c62218a08819a0ed4b24407d47b4afc8ae`
* Standalone proof and checks `518afb0457fd81eb2af14dde184a537d69afeb4a`
* Git tree of `formal/FrontierResearch/IteratorH` · `1995ed6e3cb030d1e6fbaab7e6a41e0c46423f21`
* [Audit.lean](Audit.lean) SHA-256 `efd249ea6cf34cded4054c4e2ad0e18e04122c139e1547c54af1f86bd1131725`
* [check.sh](check.sh) SHA-256 `76cbee92f72cee265301d21b3e0bcb0700d13692f73e680b68fda9a20c02a22b`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and an unused output location outside it.

```sh
./results/iterator-h/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/ith-repro"
```

| Test | Status | Coverage |
| --- | --- | --- |
| Clean Lean build | PASS | FrontierResearch.IteratorH.Result, 507 Lake jobs |
| Axiom audit | PASS | 183 declarations in 13 modules |
| Fresh kernel replay | PASS | Result and its imports |
| Repository tests | PASS | 35 tests |
| E001 to E004 | PASS | 43, 84, 63 and 190 checks respectively |
| Fresh source reproduction | PASS | Four experiments with installed runtimes |

The local script checks every new declaration's transitive axioms
against `propext`, `Classical.choice` and `Quot.sound`, then runs
`lake env leanchecker --fresh FrontierResearch.IteratorH.Result`.
The Python commands report the formal check as `NOT_RUN`. The script
runs it separately for these imports. No sampling or bounded search
enters the exclusion.

## Combined imports

The local test merge `2bd104eac8dc71f806b21ce8e82dd30599ccf777`
combines main `db10d59d581b7224e95f41c37ff241f171518be2`,
the [first three contributions](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7705055278),
[RuleTests](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7706245628)
and the proof revision above. The scoped build passed with 562 jobs.
The audits checked 596, 193, 200, 221 and 183 declarations in
RigidAnswer, BoundArguments, LinkedCalls, RuleTests and IteratorH
respectively. A temporary module importing these roots passed
fresh kernel replay. LinkedCalls imports BoundArguments.

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.LinkedCalls.Control
import FrontierResearch.RuleTests.Operators
import FrontierResearch.IteratorH.Result
```

The first extra replay wrapper used a read-only zsh variable for
the return code. Repeating with a writable variable recorded exit
code 0. The proof and scoped script were unchanged. No shared
root or proof inventory was edited. Full shared-root integration
is outside this test.
