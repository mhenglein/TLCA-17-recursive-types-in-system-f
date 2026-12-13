# Boolean pairing follow-up

13 December 2026, issue #60. Proof and note revision
7bddb3ec5282aeda2ca6222724e62a1bf476280b. The starting branch was
3854e58275d4851130c2e104d08dfcdeef670de9. Restricted results at 498fa12
preceded the positive construction. The branch merged the unchanged
#62 dependency at 202f630ccd23d90bad70c5cc34a4f724388ec625, which includes
main d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022. Compare to 202f630 to
isolate the Boolean pairing contribution. Shared ledgers and main were
not edited.

## Exact scope

Readback of Pair confirms one shared open p in [t,t] and two closed
programs, with lhs reducing up to Conv to indices 1 and 0 respectively.
Witness.existsPair quantifies t,e,p,l,r and checks the map e : t→0
at empty type and term contexts. Witness.openTest permits any raw Boolean
argument, in particular a fresh typed variable. Witness.reader uses
the stronger open function equation. Original.noEmpty concerns the older
carrier, with its extra package argument. Witness.separation combines the
modified example with the full-law exclusion for that fixed carrier.
Witness.finiteDepth compares adjacent open calls for every natural depth.

The proof-producing checker uses equality by reduction for type inference
and returns a Conv derivation for normalization. Neither checker assumes
normalization or confluence of the object calculus. No unproved search
or coercion from semantic equality is involved in the existence theorem.

## Checks

In formal/ using Lean 4.33.1 run

    lake build FrontierResearch.BooleanPairing.Unroll
    lake env lean ../results/boolean-pairing/Audit.lean | diff -u ../results/boolean-pairing/axioms.txt -
    lake env leanchecker --fresh FrontierResearch.BooleanPairing.Unroll

The last module imports the complete scoped tree, including Full,
Compare, Witness, Bound and their dependencies. It also reaches the
unmodified #62 proof and the selector exclusion. The shared import root
does not import the new modules. The repository-wide formal check was
NOT RUN. The [52 declarations](../../results/boolean-pairing/axioms.txt)
use only subsets of propext, Classical.choice and Quot.sound. The
inventory comparison passed. No sorry or new axiom.

From a clean root with Python 3.12.5 run

    /opt/homebrew/bin/python3.12 scripts/reproduce.py --output /tmp/bp17-7bddb3e

Use an unused output directory on repetition. Fresh clone PASS at
7bddb3e, 35 infrastructure tests and three registered experiments.
The Lean proof is separate from those experiments.

Scoped build PASS (194 jobs). Fresh replay PASS for both Full and
Unroll separately. The tool requires a single target for --fresh.
An initial two-target invocation was rejected before checking. The
combined Bound module then passed separately, and the final Unroll
module includes it.

## Read-only review

The restricted proofs were independently checked against their actual
hypotheses. Sites.noStable and Wide.noP allow ambient type parameters.
Signal.noNatural excludes all three programs at the closed numeral reader
with no ambient type variables. It uses a different test from Sites.

The independent positive review read Witness, Compare, Full and Unroll
and found no typing or quantifier flaw. To clarify the last scope
description in that review, noFull specializes to the Boolean reader.
The generic noRule also covers the other reader ∀B.B→X. The index of
the selected step and the two different programs at successive depths
matter. No result here identifies them or interprets every fixed point.

# Earlier Boolean reader verification

13 December 2026. Issue #60. Proof revision c93d3cc84ab1650ae509fc2333d70359bba8c6af
on a3704a0b69d6427080c7dc19da27f867f9526294.
[Argument and limits](../../notes/boolean-pairing.md).

## Commands and outcomes

From formal/ with Lean 4.33.1, the following passed. The explicit module
target matters because the shared root does not import the scoped files.

    lake build FrontierResearch.BooleanPairing.Empty
    lake env lean ../results/boolean-pairing/Audit.lean | diff -u ../results/boolean-pairing/axioms.txt -
    lake env leanchecker --fresh FrontierResearch.BooleanPairing.Empty

The build reached all six new modules. The [16 declarations](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3854e58275d4851130c2e104d08dfcdeef670de9/results/boolean-pairing/axioms.txt)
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
