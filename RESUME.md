# TLCA 17 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/479f5d4ec635c37ee95ac45ecc1943db1afb1232) · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/5b3253ac4b9fc77be4a4646f123639b78b4d6c95)

Main includes the verified work through `25a7909a7297c1909c0d35fa60fbbfa28c694a3c` and supersedes the earlier draft for those results. This snapshot uses research revision `25a7909a7297c1909c0d35fa60fbbfa28c694a3c`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Check whether the result test at the binder in C129 preserves every observation of a child. Compare the raw example in the note with the obligations imposed by a genuine split, then audit the ChildChoices modules.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/ChildChoices/Balance.lean`
- `formal/FrontierResearch/ChildChoices/Copy.lean`
- `formal/FrontierResearch/ChildChoices/Cost.lean`
- `formal/FrontierResearch/ChildChoices/Cover.lean`
- `formal/FrontierResearch/ChildChoices/Drive.lean`
- `formal/FrontierResearch/ChildChoices/Identity.lean`
- `formal/FrontierResearch/ChildChoices/Matrix.lean`
- `formal/FrontierResearch/ChildChoices/Menu.lean`
- `formal/FrontierResearch/ChildChoices/Reflect.lean`
- `formal/FrontierResearch/ChildChoices/Selection.lean`
- `formal/FrontierResearch/ChildChoices/Signals.lean`
- `notes/child-choices.md`
