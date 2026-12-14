# Validation of the arbitrary-carrier tests

14 December 2026 · 17-ARBITRARY · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · local branch `codex/tlca-17-20261214` · base `b8739ebe0adbfd378c63726c5ce5ef104b20ec79`

## One answer and the countable obstruction

[C099](../../research/claims/C099.md) · [Review](../../reviews/arbitrary-carrier.md) · formal commit `95c72952fa71d718a9f62ecf275e04c6a054ea4e`. Lean 4.33.1, one thread. Python 3.13.13. No randomized experiment, size cutoff or search premise.

Run from the repository root with the pinned Lean distribution on PATH and LEAN_NUM_THREADS=1.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    (cd formal && lake env leanchecker --fresh FrontierResearch.ArbitraryCarrier.Limit)
    ./formal/check.sh
    python3 scripts/check.py --experiments

The first three commands passed locally at this formal revision. The root built in 625 jobs as counted by Lake. All six new declarations in FrontierResearch.StageTests report precisely propext, Classical.choice and Quot.sound.

| Declaration | Checked assertion |
| --- | --- |
| reader_predicate | prescribed parent omitted, closed members inside |
| reader_countable | no countable bound on proper inside choices |
| reader_iteration | no countable bound on all proper traces |
| reader_policies | unrestricted readiness and a bounded example at ∀X.X |
| reader_controls | two bottom omissions with outsiders and the Joint trace limit |
| reader_limit | no countable bound even inside at this Joint policy |

The first five modules through Controls also passed the full root audit with 444 declarations and fresh replay before Limit was added. Input SHA-256 hashes at the six-module revision follow.

```
f9b00f72e2aff4290d9cc5ba0e85bed4b5fee6091391f2e72eb17abbbad6245c  formal/FrontierResearch/ArbitraryCarrier/Controls.lean
17290b4a15b9b0a9906554bbb5940139652f2c56975ee0791752ad7778edf9de  formal/FrontierResearch/ArbitraryCarrier/Countable.lean
11c91c34fc8645e28351c9748a296e3c47b85ec11b862b79037000a4d31f7760  formal/FrontierResearch/ArbitraryCarrier/Cut.lean
3705fba520cb07f786b5f9556f819524e00b8156c608edf6be467e5391da654c  formal/FrontierResearch/ArbitraryCarrier/Limit.lean
c46f1882a59e5f6e6435175d283f83c45d16f1a62eada00d75029e4ace794cfe  formal/FrontierResearch/ArbitraryCarrier/Reader.lean
2f7c5ea80e820ff620bc8bffd441f7af93704e32c76d20c36ceb4ec987a9e747  formal/FrontierResearch/ArbitraryCarrier/Record.lean
```

The full formal check at the six-module revision passed all 445 declarations, the inventory kernel replay, and fresh root replay including imports. The ledger checker initially rejected a heading separator. Correcting the two new headings and rebuilding the generated index fixed it. The repository check then passed all 35 tooling tests and E001–E004. These are existing bounded controls. The new mathematical implication uses Lean alone.

## The full H law and fresh choices

[C100](../../research/claims/C100.md) · [Review](../../reviews/carrier-amplification.md) · formal commit `5f6a7f0bb6485890e74129b048f7059c8a647073`. Same toolchain and thread limit. No search bound on carriers, closed types, programs or their conversions. Check.norm in Full.reduce constructs a proof for a single beta reduction calculation, with explicit eta conversions thereafter.

    (cd formal && lake build +FrontierResearch.CarrierAmplification.Controls)
    (cd formal && lake env leanchecker --fresh FrontierResearch.CarrierAmplification.Controls)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)

These passed locally. The first build counted 252 jobs. Under FrontierResearch.StageTests the first six entries below use exactly propext, Classical.choice and Quot.sound. The sample uses propext and Quot.sound, the packages only propext.

| Declaration | Checked assertion |
| --- | --- |
| continuation_split | full H law implies H(T) ≤ T |
| continuation_request | one predicate supports both inputs, in both directions |
| continuation_union | exact observation of an arbitrary union |
| continuation_deletion | one graph distinguishes all the deletions |
| continuation_binder | the split violates the syntactic check |
| continuation_exclusion | no full H law if the check holds |
| continuation_sample | unsafe, non-bare example with both program types inhabited |
| continuation_packages | hypothesis fails at both recovery and iteration controls |

Source SHA-256 hashes follow.

```
a300e9d460c1628844fadb2badfccd57bd5968ac294ef7950e38e232e15b3c1f  formal/FrontierResearch/CarrierAmplification/Change.lean
dcbd695d3295193c60441a3f0891e702e036e242262472a41aae67a283b4e866  formal/FrontierResearch/CarrierAmplification/Controls.lean
fcf00e0ce79ad849a3fceba93f7b06fb99cdb6197cd2e57a31f9777fa4f8fff7  formal/FrontierResearch/CarrierAmplification/Deletion.lean
4a14d5a509c11ec7355f89eef0387a14a352021de82fd73940a87506cfe7e0a2  formal/FrontierResearch/CarrierAmplification/Full.lean
a9be1c0758282635ca6be34e0e80afccc417ccdb0411ffe3bad139bc2cee0ab2  formal/FrontierResearch/CarrierAmplification/Operations.lean
8533b465660fb8cadc770ee947a15404fb37d47a4773c1bf097763c06d8b0046  formal/FrontierResearch/CarrierAmplification/Slot.lean
5b897c60d85868ecb363da8b6c8df75168b715bcdb7d6e07e54779792ce6ef56  formal/FrontierResearch/CarrierAmplification/Union.lean
```

The complete formal check passed all 453 audit declarations, kernel replay and fresh root replay. The repository check with experiments passed 35 tests and E001–E004. No computation is a premise of the general implication.

## Positive binder test

[C101](../../research/claims/C101.md) · [Review](../../reviews/positive-requests.md) · formal commit `046ef960cdddf6a7e54ab30d6f3719e74eaddeb2`. Same pinned distribution and thread limit.

    (cd formal && lake build +FrontierResearch.PositiveRequests.Controls)
    (cd formal && lake env leanchecker --fresh FrontierResearch.PositiveRequests.Controls)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)

All four passed. The first build reported 257 jobs. In FrontierResearch.StageTests, continuation_choices, continuation_binders and continuation_either use propext, Classical.choice and Quot.sound. The continuation_positive_sample theorem uses propext and Quot.sound, continuation_remaining only propext. The ordinary endofunction limitation is outside Lean.

```
085592d6494babddb66e4d9072aea5be3f78119705810d12fd9ea0c96aca4b3c  formal/FrontierResearch/PositiveRequests/Boundary.lean
31dc43d45e968da3679e7b0fb48f9183c507d42be5b16e1541d37aec1384305b  formal/FrontierResearch/PositiveRequests/Choice.lean
909b17606bece491a860ea191f6fd627a5c91c823649f5de24bf338da9428248  formal/FrontierResearch/PositiveRequests/Controls.lean
a0f9946d66e4dd5fc65504985a421c1ad39b8c50d946bda4742b440157b5db50  formal/FrontierResearch/PositiveRequests/Spine.lean
b269f023c702b5e1d3d4667ce8574d44c3a4fbeb2e3b08db7d75e7b7f4d7fddc  formal/FrontierResearch/PositiveRequests/Syntax.lean
```
