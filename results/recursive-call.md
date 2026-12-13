# Recursive-call tests and verification

13 December 2026 · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/55115450d50bf2785a108a232c9027fd461de71b) · [Independent checks and limits](../reviews/recursive-call.md) · [Handoffs](../reviews/parallel-integration.md) · [Final GitHub readback](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64)

## Scope

The [public declarations](../formal/FrontierResearch.lean) under `FrontierResearch.StageTests` state the checked conclusions. [C054](../research/claims/C054.md) through [C062](../research/claims/C062.md) separate the conditional and carrier-specific statements. The two [standalone articles](../README.md#build-the-working-paper) are unchanged from [1974921](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/19749217e30aac46cc456e432fa36b91ec112d46). [Their earlier check](retractions.md) records the standalone builds, rendering and external citation limits. The later findings are in the linked notes.

## Reproduction

From the repository root with Lean 4.33.1 and Python 3.12.5 on PATH, run

```sh
LEAN_NUM_THREADS=1 ./formal/check.sh
python3.12 scripts/check.py --experiments
```

The ordinary checker and formal checker have separate receipts. Run `python3.12 scripts/reproduce.py --output <unused-directory>` from a clean checkout for a committed-source reproduction of the ordinary checks. Include `--formal` to run the repository's formal audit with it. The standalone command above adds the fresh replay.

### Root

First, at [8a0d283](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8a0d2833de272bdcecffa4a1cebb3d5bdd4616f0), I checked 294 exact axiom sets and replayed all imports with `lake env leanchecker --fresh FrontierResearch` after an incremental build in a clean clone. The later #56 handoff added the single-coordinate failure, typing at all command lengths and the port count. The final proof revision is `55115450d50bf2785a108a232c9027fd461de71b`.

### Additional files outside the root

From `formal/` after the main build, run

```sh
LEAN_NUM_THREADS=1 lake env lean ../experiments/selector-reader/Reader62.lean
LEAN_NUM_THREADS=1 lake env lean --root=../results/child-transform ../results/child-transform/ReaderCases.lean
```

I checked both scripts in the combined tree after adding #61 to the seven released snapshots. The #61 test reported eleven axiom sets. The #58 test elaborated and a separate `lake env leanchecker ReaderCases` passed on its compiled output with its output directory added to LEAN_PATH. This last invocation was a normal kernel check. [The worker's record](child-transform/reader-family.md#joint-check-of-the-positive-result) separately describes its fresh run. These scripts and their imported sources did not change when adding #68 or the final #56 files. They remain separate from the root count.

The [new experiment](../experiments/records/E004.md) returned 190 expected results, 6,239 contractions and 177,046 visits. The limits are fixed in the program. A passed comparison of sample terms cannot establish an exclusion for every possible program.

### Preliminary failures

A preliminary command used an unsupported pretty-printing option and a GitHub read from a local clone whose origin was a filesystem path. I read the unchanged declarations without that option and verified the handoff from the actual GitHub checkout. A scratch wrapper first referred to a different `separation` theorem. Qualifying `BooleanPairing.Head.separation` fixed the failed elaboration. [The construction review](../reviews/recursive-call.md) documents the earlier type-index failure. The formal evidence here concerns only the corrected versions.
