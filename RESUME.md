# TLCA 17 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/5c19057f3505add69c5c03fd95bdd0206b4b8999) · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/c924e244a3d0240fa03032c3840e5bdc1c5543a4)

Main includes the verified work through `bf477c03540e07983945744381144a8c8b0abfe5` and supersedes the earlier draft for those results. This snapshot uses research revision `bf477c03540e07983945744381144a8c8b0abfe5`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Track one marker through both programs under the C131 least test. Check the descent measure in MarkerChanges and distinguish a test on a putative carrier from an exclusion of every carrier.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/MarkerChanges/Bag.lean`
- `formal/FrontierResearch/MarkerChanges/Count.lean`
- `formal/FrontierResearch/MarkerChanges/Decrease.lean`
- `formal/FrontierResearch/MarkerChanges/Forest.lean`
- `formal/FrontierResearch/MarkerChanges/Slot.lean`
- `formal/FrontierResearch/MarkerChanges/Supply.lean`
- `formal/FrontierResearch/MarkerChanges/Terms.lean`
- `formal/FrontierResearch/MarkerChanges/Transfer.lean`
- `notes/marker-changes.md`
