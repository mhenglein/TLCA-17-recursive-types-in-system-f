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
