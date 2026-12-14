# TLCA 17 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/a5c9bacf03a8fd1a9e2855e8abc87a2cee5b74dc) · [Coordination issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/d7b6fc627fa300d19d7580d7d5846b7d3a801d5e)

Main now includes work through `837c28a2ccf57be6ef4763bab165ba7b8043a812` and supersedes the earlier snapshot for that work. This draft uses source revision `9e2e1f0bb4a126b4ad0196b858bbc332d8326dde` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

C114 has different types B and T. Test replacement values in the linked decoder experiment for the required same-type split. Check admissibility, the restored controls, and the full Lean audit before drawing any conclusion.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/ReplacementValues/Agreement.lean`
- `formal/FrontierResearch/ReplacementValues/Delay.lean`
- `formal/FrontierResearch/ReplacementValues/Operator.lean`
- `formal/FrontierResearch/ReplacementValues/Pad.lean`
- `formal/FrontierResearch/ReplacementValues/Pair.lean`
- `formal/FrontierResearch/ReplacementValues/Probe.lean`
- `formal/FrontierResearch/ReplacementValues/Restore.lean`
- `formal/FrontierResearch/ReplacementValues/Result.lean`
- `formal/FrontierResearch/ReplacementValues/Transfer.lean`
- `formal/audit.json`
- `notes/replacement-values.md`
