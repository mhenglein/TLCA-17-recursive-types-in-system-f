# Boolean reader verification

13 December 2026. Issue #60. Proof revision c93d3cc84ab1650ae509fc2333d70359bba8c6af
on a3704a0b69d6427080c7dc19da27f867f9526294.
[Argument and limits](../../notes/boolean-pairing.md).

## Commands and outcomes

From formal/ with Lean 4.33.1, the following passed. The explicit module
target matters because the shared root does not import the scoped files.

    lake build FrontierResearch.BooleanPairing.Empty
    lake env lean ../results/boolean-pairing/Audit.lean | diff -u ../results/boolean-pairing/axioms.txt -
    lake env leanchecker --fresh FrontierResearch.BooleanPairing.Empty

The build reached all six new modules. The [16 declarations](../../results/boolean-pairing/axioms.txt)
use only subsets of propext, Classical.choice and Quot.sound. Fresh
kernel replay passed. No local axioms or admitted proofs.

From the clean repository root, the default Python 3.9.6 failed the
version gate. Python 3.12.5 passed infrastructure (35 tests) and both
registered experiments in a fresh clone.

    /opt/homebrew/bin/python3.12 scripts/reproduce.py --output /tmp/tlca17-bp-c93d3cc-312

Use a fresh output path on repetition. The experiments are existing
repository checks. No search verdict enters this proof. The global
formal target was NOT RUN. Scoped replay above covers the new imports.
No shared audit, aggregator or registry change is part of this branch.

## Independent read-only review

A separate reviewer inspected the open context, lifted types, specialization,
both projections and raw separation, then rechecked the generalized tree,
proper retraction, empty result and note at c93d3cc. No blocking finding.
The first review's wording about sampling was corrected on recheck.
Only constructors identifying the two inputs are excluded by noSampling.
The tree result fixes the node and varies the decoder. Neither rules out
all carriers. The result about closed inhabitants uses ordinary normalization
beyond toEmpty. The original documentation gap was resolved in the note.
Review covered proof scope and definitions, not priority or integration.
