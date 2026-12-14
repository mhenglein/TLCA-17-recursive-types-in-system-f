# Checks for linked calls

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106) · [Result](../../notes/linked-calls.md) · [Review](../../reviews/linked-calls.md)

* Main base `fb6385c68fda855f55f106c39b45576b3e530153`
* Dependency [BoundArguments](../bound-arguments/checks.md) at `c23923bc7f09fdf84d9aa7754e85cba9262895e2`
* Clean replay commit `b663a1328d50fe8c14c0487083b023d2f2e8a984`
* Git tree of `formal/FrontierResearch/LinkedCalls` · `7440475ff04db4eb80b606aaf0585656a2faeba2`
* [Audit.lean](Audit.lean) SHA-256 `f58fd427eb74b873b2d9dfdf5567f766dd2cfdf2fcf5167019a6df1f5c7e8df2`
* [check.sh](check.sh) SHA-256 `9b4345ae4ebc5bf33866f248be9d239ee013bf85e40bae755ff058fd9f9a7992`
* macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1 release `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`

Use a clean clone and a new output directory outside the repository.

```sh
./results/linked-calls/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output "$(dirname "$PWD")/linked-repro"
```

| Test | Status | Coverage |
| --- | --- | --- |
| Fresh build | PASS | FrontierResearch.LinkedCalls.Control, 199 Lake jobs |
| Axiom audit | PASS | 200 declarations in all 10 new modules, transitive axiom sets |
| Fresh kernel replay | PASS | Control and imports |
| Repository checks | PASS | 35 tests |
| E001 to E004 | PASS | 43, 84, 63 and 190 checks |
| Clean committed source reproduction | PASS | Same experiments with installed tools |
| Shared formal inventory in Python receipt | NOT_RUN | The shell test covers the new formal modules separately |

The only permitted axioms were `propext`, `Classical.choice` and
`Quot.sound`. Each deterministic experiment had a 60 second timeout.
Contractions and limits were 615/20000, 1528/20000, 1051/20000 and
6239/100000. Untyped visits for E002 to E004 were 47087/100000,
30122/100000 and 177046/1000000. These counts check for regressions.
The exclusions use proofs, without a search bound.

## Integration test

The local test merge `6b49ce62fda3286d1c3d0a13635335e6cdbb56af`
combined current main `ba6946c62218a08819a0ed4b24407d47b4afc8ae`,
the replay commit above, and [RigidAnswer](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7704236177)
at `8459ae43e4e300ae10d7a480b673b1512229ab38`. RigidAnswer is independent
of this proof. Both roots built together in 259 Lake jobs. A temporary
module with exactly these imports passed fresh kernel replay.

```lean
import FrontierResearch.RigidAnswer.Control
import FrontierResearch.LinkedCalls.Control
```

The three audits on this merged tree counted 596, 193 and 200 declarations
in 26, 9 and 10 modules respectively. Repository tests and all four
experiments passed again. No shared import or record was changed.

The first test of the final prose failed the local link check.
Two adjacent bracketed type applications and parenthesized arguments
looked like Markdown links. A space between those arguments fixes the
rendering. The proof files and their checked hashes are unchanged.
