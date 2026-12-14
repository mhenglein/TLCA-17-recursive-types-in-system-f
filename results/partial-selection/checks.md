# Checks for the fixed type at all heights

14 December 2026 · [Issue 115](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/115) · [Argument](../../notes/partial-selection.md) · [Review](../../reviews/partial-selection.md)

- Base 3f171a5882cead8423690b82d933accb5fcf2a57
- First five modules 6fdfda34be0785345c4f1e00f29f09754f909bc7
- Proof ca08ac0cd83c76db9d5b18f7327ead89e555c606
- Git tree of `formal` 396dae7ecc35b119ccf94acb06911de5be5b417e
- Git tree of `formal/FrontierResearch/PartialSelection` c42f8e59194e0a41bc7c3ef4a42630dd48a8914b
- [Audit.lean](Audit.lean) SHA-256 `8f278eef41a25793b4091f15fe5abc8111ffcaa82c5e2543f91b6ff0d920976b`
- [check.sh](check.sh) SHA-256 `695ed1eccad898bbf7d54a665a8492f5c76e6f721f067a6975aef3e0b1d9adb3`
- macOS 15.7.9 arm64, Python 3.12.5 and Lean 4.33.1

From a clean checkout with the pinned toolchain, use a new output
directory outside the checkout.

```sh
./results/partial-selection/check.sh
python3.12 scripts/check.py --experiments
python3.12 scripts/reproduce.py --output ../partial-selection-reproduction
```

**Proof PASS.** A fresh clone built through Escape at 6fdfda3
and advanced by fast-forward to ca08ac0. The initial modules
remained identical. The script completed 716 build jobs, checked
127 declarations in all ten new modules, ran the examples and
replayed the final module and imports in a fresh kernel environment.
The audit allows only propext, Classical.choice and Quot.sound.

**Combined PASS.** With `partial-selection` appended to the study list
in `results/rigid/check.sh`, the same formal tree built in 1,259 jobs.
The fourteen audits checked 4,315 declarations in 259 modules.
The fresh replay of the combined import with the default library
passed. This build used incremental dependencies. The standalone
check above built its dependencies from source.

**Research PASS.** A clean clone of 667133dd40bb59dcebd5600338a02e48baccedef
passed both research commands, including 35 tests, E001 to E004
with 43, 84, 63 and 190 checks, and reproduction in a fresh checkout.
The optional formal step in the research command was NOT RUN.
The proof checks ran separately. This final record and the review
addendum change no Lean source or replay script.
