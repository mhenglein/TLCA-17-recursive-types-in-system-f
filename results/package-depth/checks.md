# Checks for package depth

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7714257284) · [Argument](../../notes/package-depth.md) · [Review](../../reviews/package-depth.md)

- Parent f3cf2cdfa62d73b6622fb9bbbb82f52dc67c9099
- Proof df036f79a7f5c8c0ae213c4776800fcd075baefb
- Git tree of `formal` d1f1c77361b0e35ddb28eff4ea3b21881b0b9afd
- Git tree of `formal/FrontierResearch/PackageDepth` 893e3723c5eba66216f2709ffc83fbbe9e62252e
- [Audit.lean](Audit.lean) SHA-256 `1e7cc15ff70592795ff9394ac6e471319aeafe0e9478efc2454660452c6f848a`
- [check.sh](check.sh) SHA-256 `411adaf3766755fbae8a9e6b4b4aaa4c14143edc9e6fe7b7b69ee9678a224f99`
- macOS 15.7.9 arm64, Python 3.12.5, Lean 4.33.1

## Standalone check

From a fresh clone with the pinned toolchain installed, run

```sh
./results/package-depth/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output ../package-depth-reproduction
```

Use an unused directory outside the checkout for the last command.
The proof check passed at df036f7 with no pre-existing Lean outputs.
706 build jobs completed. The audit inspected 511 declarations in all
35 new modules and tested the displayed instances. Only propext,
Classical.choice and Quot.sound are allowed. The fresh kernel replay
passed for FrontierResearch.PackageDepth.Result and all its imports.

## Combined imports

PASS with [main 23bab92](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/23bab929202a477e0b34977a0ec023288666d833).
The merged formal tree is 024e5a5ff3efde4f5d0f3669175d4ef2aee23daf.
The initial local comparison used ca64f5e. Its formal tree and
combined script are identical to 23bab92. Add `package-depth` after
`branch-offers` in the study list of `results/rigid/check.sh` and
run that script on the merged tree. The incremental build completed
1,249 jobs. The thirteen audits covered 4,188 declarations in
249 modules. The fresh kernel replay of RigidCombined with the
default library and all thirteen studies passed. No timing or
bounded search assumption enters the proof.

## Research checks

At 55bc4400506b247a348ef10d3ed2cfe7dbd25119 a clean clone passed
both Python commands above. All 35 tests passed. E001 through E004
passed with 43, 84, 63 and 190 checks. The reproduction receipt
identifies this revision and reports PASS for infrastructure and all
four registered experiments. The optional formal stage inside the
research command was NOT RUN. The standalone and combined Lean
checks above ran separately. This entry changes only this record.
