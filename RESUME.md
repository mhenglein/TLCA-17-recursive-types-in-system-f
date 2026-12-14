# TLCA 17 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/5c19057f3505add69c5c03fd95bdd0206b4b8999) · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/331d08b4141e3fc86d06a6b567a5f53d533c90e4)

Main includes the verified work through `bf477c03540e07983945744381144a8c8b0abfe5` and supersedes prior drafts for those results. This snapshot uses research revision `bf477c03540e07983945744381144a8c8b0abfe5`. Any further sources below are provisional.

## Where to resume

Track one marker through both programs under the C131 least test. Check the descent measure in MarkerChanges and distinguish a test on a putative carrier from an exclusion of every carrier.

## Verification

Check current ownership and read the issue before resuming. The integration check covered file integrity for provisional sources. Recheck any new claims and reconcile the inventories before publication. Keep this note off main.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

## Differences from the baseline

- `formal/FrontierResearch/MarkerChanges/Bag.lean`
- `formal/FrontierResearch/MarkerChanges/Count.lean`
- `formal/FrontierResearch/MarkerChanges/Decrease.lean`
- `formal/FrontierResearch/MarkerChanges/Forest.lean`
- `formal/FrontierResearch/MarkerChanges/Invariant.lean`
- `formal/FrontierResearch/MarkerChanges/Members.lean`
- `formal/FrontierResearch/MarkerChanges/Prices.lean`
- `formal/FrontierResearch/MarkerChanges/Single.lean`
- `formal/FrontierResearch/MarkerChanges/Slot.lean`
- `formal/FrontierResearch/MarkerChanges/Supply.lean`
- `formal/FrontierResearch/MarkerChanges/Terms.lean`
- `formal/FrontierResearch/MarkerChanges/Transfer.lean`
- `formal/FrontierResearch/MarkerChanges/Visible.lean`
- `formal/FrontierResearch/MarkerChanges/Walk.lean`
- `notes/marker-changes.md`
