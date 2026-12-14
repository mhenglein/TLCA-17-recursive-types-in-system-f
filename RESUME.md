# TLCA 17 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/fb6385c68fda855f55f106c39b45576b3e530153) · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/787dc0ff20e2c72cb08129a5a8381b73f7a38124)

Main includes the verified work through `6b387a7c5628024876039f999a44ad428b465ccd` and supersedes the earlier draft for those results. This snapshot uses research revision `6b387a7c5628024876039f999a44ad428b465ccd` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C115 controls admissible replacements at matching types. Check whether finite observations of the actual encoder and decoder force a strict increase in test complexity. Quantifiers can label an entire subtree. No arbitrary-type obstruction is established.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/FiniteObservations/Bounds.lean`
- `formal/FrontierResearch/FiniteObservations/Copy.lean`
- `formal/FrontierResearch/FiniteObservations/Plans.lean`
- `formal/FrontierResearch/FiniteObservations/Typing.lean`
- `formal/FrontierResearch/FiniteObservations/Witness.lean`
- `notes/finite-observations.md`
