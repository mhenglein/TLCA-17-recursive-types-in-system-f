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
