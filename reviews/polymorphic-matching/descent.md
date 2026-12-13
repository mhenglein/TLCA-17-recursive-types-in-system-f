# Boolean descent verification

13 December 2026. [Issue 66](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/66).
Proof revision 30580b196a08b8e44f2301a6a7bd3335bdf48bc4.
[Proof and limits](../../notes/polymorphic-matching.md#full-recursion-rules-out-positive-occurrences-of-the-final-variable).

## Checks

In formal/ using Lean 4.33.1

    lake build FrontierResearch.PolymorphicMatching.Descent
    lake env lean ../results/polymorphic-matching/descent/Audit.lean | diff -u ../results/polymorphic-matching/descent/axioms.txt -
    lake env leanchecker --fresh FrontierResearch.PolymorphicMatching.Descent

Build, audit and fresh kernel replay PASS. [Ten declarations](../../results/polymorphic-matching/descent/axioms.txt)
depend only on subsets of propext, Classical.choice and Quot.sound.
Global formal root NOT RUN. No shared registry, audit or import changes.

At the clean proof revision from the root with Python 3.12.5

    python3.12 scripts/reproduce.py --output "$(mktemp -d)/repro"

PASS for infrastructure and all three experiments. The experiments
are regression checks only.

## Review

Independent read-only review checked the semantic substitution in
compute, both selectors, monotonicity and closedness in embeddings,
the seed and the induction in birth. It confirmed the unsafe binder
and the final variable polarity of exampleT. The earlier erasure
model theorem does not imply the tagged-model result.

The noBound argument needs every stage as a subset, not only its new
path tokens. The noRule and noQuantified proofs use this stronger
inclusion via unionPass. The Boolean argument chooses a single passing
selector. The quantified argument reuses C019 directly. Neither
uses the back map, so this is not a distinction between the full
rule and every possible iterator. No claim of priority or exhaustive
coverage of mixed binders.
