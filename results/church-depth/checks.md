# Checks for the fixed Church programs

14 December 2026 · [Issue 108](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108#issuecomment-7716316304) · [Argument](../../notes/church-depth.md) · [Review](../../reviews/church-depth.md)

- Initial plan at 648728b, refreshed with main de3b66b, 657f0cd and 58c5e6c.
- Complete Lean proof 34c428ccbec41e3447ceb2facfbbb8f2b7f20d1e
- Audited revision f7a68d001310995816ec3920dc98b7943461d967
- Git tree of `formal` 31ab76a2c800f53e302b550b067a7b5610f03f5c
- Git tree of `formal/FrontierResearch/ChurchDepth` 43bdd4a73772a91e56f4863634ea607bc266dcb1
- [Audit.lean](Audit.lean) SHA-256 `4bd45ccc189ef3a069003a61658214b3603effc3daf0d2c5286d630857a11314`
- [check.sh](check.sh) SHA-256 `335fb5612c7826006f27f0ade68a6bf023e4109e06bfd279b95bbd87972acd36`
- macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1

Run the first command in a clean clone with the pinned toolchain.
Use an unused output directory outside the repository.

```sh
./results/church-depth/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output ../church-depth-reproduction
```

**Standalone PASS.** A fresh clone built 712 jobs and checked
99 declarations across six modules at 7127785. The same clone
advanced by fast-forward to 55acfda and checked 183 declarations
in fifteen modules. Both imports passed fresh kernel replay.
The final proof built in 724 jobs in this clone. The audit
checked 201 declarations in all eighteen modules, the concrete
examples and the public statements. It permits only propext,
Classical.choice and Quot.sound. Fresh kernel replay passed for
the result and its imports.

The example for seven requests at index two initially failed
because the arithmetic tactic did not identify the indices
written as sums with numeral indices. The audit now rewrites
at explicit indices and checks the resulting integer equality.
No theorem changed in this fix.

**Combined PASS.** The supplemental script with the Church
entry added to [the list](../rigid/check.sh) completed 1,277
build jobs. The fifteen audits covered 4,516 declarations in
277 modules. Fresh kernel replay of RigidCombined with the
default library passed. This build reused dependencies. The
standalone clone above built its dependencies from source.

**Research PASS.** At af115dabeef499d319047983e5422af7eec0718c,
the two research commands passed 43 tests and E001 through
E004 with 43, 84, 63 and 190 checks. The second command used
a fresh checkout. Its optional formal step was NOT RUN. Lean
checks ran separately. The repository checker reports the 277
supplemental modules outside its default import roots and the
existing length of STATE.md. These modules are included in the
joint check above. The review and verification addenda do not
change any Lean file or build script.
