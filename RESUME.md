# Draft · TLCA 17 · Arbitrary representations in System F

14 Dec 2026, 13:28 UTC · [Coordination issue #105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Published results](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/main)

**Work in progress.** The last reviewed research commit is `63b7e75236698a204bc288c0ec6f67a51363ba11`. This snapshot uses `8766ab2da3f065ed66a3b6da8102d74548cc4883` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Start with research/claims/C111.md. Check the SwappedModels argument on finite stacks. Can the interchanged interpretations force an unbounded requirement on one fixed finite representation? Keep the specific-package exclusion separate from the general question.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

The following files differ from the last reviewed research commit. Some modules may be incomplete or missing imports, audit entries or tests.

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/SwappedModels/Control.lean`
- `formal/FrontierResearch/SwappedModels/Exchange.lean`
- `formal/FrontierResearch/SwappedModels/Initial.lean`
- `formal/FrontierResearch/SwappedModels/Interpret.lean`
- `formal/FrontierResearch/SwappedModels/Meaning.lean`
- `formal/FrontierResearch/SwappedModels/Operators.lean`
- `formal/FrontierResearch/SwappedModels/Pointer.lean`
- `formal/FrontierResearch/SwappedModels/Readers.lean`
- `formal/FrontierResearch/SwappedModels/Rectangle.lean`
- `formal/FrontierResearch/SwappedModels/Reflect.lean`
- `formal/FrontierResearch/SwappedModels/Row.lean`
- `formal/FrontierResearch/SwappedModels/Sound.lean`
- `formal/FrontierResearch/SwappedModels/Trace.lean`
- `formal/FrontierResearch/SwappedModels/Typing.lean`
- `formal/audit.json`
- `notes/swapped-models.md`
