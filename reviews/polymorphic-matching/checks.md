# Shared path review

13 December 2026. Issue #60. Proof revision
18b98ee9ea7c39634cff26131e9b89327907a3de from
d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022.
[Statement and limits](../../notes/polymorphic-matching.md).

PASS from formal/ with Lean 4.33.1, including fresh kernel replay.

    lake build FrontierResearch.PolymorphicMatching.Paths
    lake env lean ../results/polymorphic-matching/Audit.lean | diff -u ../results/polymorphic-matching/axioms.txt -
    lake env leanchecker --fresh FrontierResearch.PolymorphicMatching.Paths

All eight audited declarations use subsets of propext, Classical.choice
and Quot.sound. Global formal root NOT RUN. Integration into the shared
imports, audit and research records is pending.

PASS at the clean proof revision from repository root, Python 3.12.5.

    python3.12 scripts/reproduce.py --output "$(mktemp -d)/repro"

Infrastructure and E001, E002, E003 passed. None tests general pairing.

Independent read-only review confirmed that the missing token from the
low witness works uniformly by monotonicity in both directions. It
checked path orientation and warned that the infinite model supplies
no finite width bound. The reviewer identified missing syntax coverage.
The proof revision adds raw, typed, agree, bridge and separate to close
that gap. The two type parameters of interest are the ambient count n
and the fixed well-formed carrier t. The depth k varies independently.

Follow-up independent review confirmed the syntax layer, false subtree
first, true at index zero after substitution, and the use of soundness.
The environments agree on both relevant slots and may differ beyond
them. The finite-menu argument is an ordinary proof only.

## Fixed carrier follow-up

Proof revision 5887ceb8b046d7ecf181958722306227b42063fb. The first
version's growth proof stands. Its open existence question is superseded
by [the #62 application](../../notes/polymorphic-matching.md#one-fixed-carrier).

From the repository root, Lean 4.33.1 and Python 3.12.5, PASS.

    bash results/polymorphic-matching/check-fixed.sh
    python3.12 scripts/reproduce.py --output "$(mktemp -d)/repro"

The script uses Check and Reader from the #62 Git object
202f630ccd23d90bad70c5cc34a4f724388ec625, plus this branch's proof
files. They build in an isolated temporary Lake project, removed on
exit. Fixed.lean stays in results until the dependency lands. Early
manual search-path tests failed to resolve SystemF and leanchecker.
The isolated project resolves both. Fresh kernel replay passed.
antichain, Fixed.openReader, Fixed.witness, Fixed.programs, Fixed.growth
and Fixed.infinite each report only propext, Classical.choice and
Quot.sound. Clean checkout reproduction passed infrastructure and all
three experiments. Whole-project formal check NOT RUN.

This replay does not include #62 Separation or the other branch's
dummy-free variant. Local commit 7bddb3e, BooleanPairing/Witness.lean,
also supplies empty and pairing. Reading its two projections as the
two cases of Paths.Pair gives the same orbit consequence by ordinary
application. No claim that the specific inhabited T in Fixed maps to empty.

Independent follow-up review verified the opposite-branch seed,
depth-one reflection, the open variable order, both closed projection
typings and the instantiation of recovery. The reviewer independently
repeated the pinned script including fresh replay and obtained PASS.
