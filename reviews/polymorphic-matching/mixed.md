# Mixed result variable checks

13 December 2026. [Issue 66](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/66).
Proof commit e37d44bf352e2e84bb352702f1072a66ca6100e0 on base
448508ad5d1e97ae40877a74dfa8bb2cc940e902.
[Result and counterexamples](../../notes/polymorphic-matching-mixed.md).

From formal/ with Lean 4.33.1

    lake build FrontierResearch.PolymorphicMatching.Mixed
    lake build FrontierResearch.PolymorphicMatching.MixedBoundary
    d=../results/polymorphic-matching/mixed
    lake env lean "$d/Audit.lean" | diff -u "$d/axioms.txt" -
    lake env lean "$d/Boundary.lean" | diff -u "$d/boundary.txt" -
    lake env leanchecker --fresh FrontierResearch.PolymorphicMatching.Mixed
    lake env leanchecker --fresh FrontierResearch.PolymorphicMatching.MixedBoundary

Scoped builds and both audit comparisons PASS. The 18 declarations
use only subsets of propext, Classical.choice and Quot.sound.
Whole-project formal checks NOT RUN. Shared root and registry unchanged.

At the clean proof commit, Python 3.12.5

    python3.12 scripts/reproduce.py --output "$(mktemp -d)/repro"

PASS for infrastructure and all three registered experiments. These
are regressions only. No experimental conclusion enters either proof.

Independent read-only review checked the boundary construction, including
wrap and read at the lifted index, iteration at a fixed handler and
strict tower growth. The #62 instances follow by reading the two result
paths. No import from that branch is needed. Nonexistence of a passing
upper bound for this semantic sequence does not rule out an upper
bound for a proposed constructor's specific diagonal stages.

Both fresh kernel replays PASS. Independent review of Mixed also
confirmed the choice of extreme candidates for collapse, the direction
of variance, the finite list accumulated in closeLine and the
accessible-tree self-edge for boolean. In fails the two functions pass
separately and their union fails. They are not an increasing sequence.
