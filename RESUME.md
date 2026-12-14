# TLCA 17 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/4fa7c9940f6b89be36282acfc7905187466924f7) · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/356642a1e46c2abe4885b03d5e3839efd05e3542)

Main includes the verified work through `a5ab624c5f9a3660abe14370391ed2b1666288ae` and supersedes the earlier draft for those results. This snapshot uses research revision `a5ab624c5f9a3660abe14370391ed2b1666288ae`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C124 excludes the Church carrier for the chosen H. Check whether nested choices force the same obstruction on any other carrier. Audit the new modules against the surviving examples.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/NestedChoices/Blocks.lean`
- `formal/FrontierResearch/NestedChoices/Body.lean`
- `formal/FrontierResearch/NestedChoices/Challenge.lean`
- `formal/FrontierResearch/NestedChoices/Church.lean`
- `formal/FrontierResearch/NestedChoices/Codes.lean`
- `formal/FrontierResearch/NestedChoices/Coincidence.lean`
- `formal/FrontierResearch/NestedChoices/Controls.lean`
- `formal/FrontierResearch/NestedChoices/Demand.lean`
- `formal/FrontierResearch/NestedChoices/Gate.lean`
- `formal/FrontierResearch/NestedChoices/Grammar.lean`
- `formal/FrontierResearch/NestedChoices/Inner.lean`
- `formal/FrontierResearch/NestedChoices/Readers.lean`
- `formal/FrontierResearch/NestedChoices/Spine.lean`
- `formal/FrontierResearch/NestedChoices/Towers.lean`
- `formal/FrontierResearch/NestedChoices/Unrestricted.lean`
- `notes/nested-choices.md`
