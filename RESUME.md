# TLCA 17 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/db10d59d581b7224e95f41c37ff241f171518be2) · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/0ff6947ab6ea633b509d5f08cad1f784924489cf)

Main includes the verified work through `fd6fa213d653edbcd67f2ee75088c7b3d305f98f` and supersedes the earlier draft for those results. This snapshot uses research revision `1d19895dc107664b1440077f90e63473c79c1c9d`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C121 requires agreement of price sets under the stated freshness hypotheses. Compare requests across the same two program traces, including structured returns. Audit the paired trace modules and test the positive controls. Neither surviving address gives an actual representation.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/PairedTraces/Block.lean`
- `formal/FrontierResearch/PairedTraces/Compare.lean`
- `formal/FrontierResearch/PairedTraces/Fields.lean`
- `formal/FrontierResearch/PairedTraces/Pairs.lean`
- `formal/FrontierResearch/PairedTraces/Raw.lean`
- `formal/FrontierResearch/PairedTraces/Read.lean`
- `formal/FrontierResearch/PairedTraces/Result.lean`
- `formal/FrontierResearch/PairedTraces/Spine.lean`
- `formal/FrontierResearch/PairedTraces/Survive.lean`
- `formal/audit.json`
- `notes/paired-traces.md`
- `research/approaches/A126.md`
- `research/claims/C122.md`
- `reviews/paired-traces.md`
