# Verification of the selector argument

13 December 2026 · session 17-selector-unions · [issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) · [proof note](../../notes/selector-unions.md)

The [proof revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f5bad0bf3a7705964b93d0c463b57130accd1bef) is `f5bad0bf3a7705964b93d0c463b57130accd1bef`. It adds five Lean modules to verified main `deff940ad87dfbfa9c63485da4499af9533a0584`. The original base was `5782edf3641cb46838b91ddbb5c8b2648a416f23`. I first used the [released dependency](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f6be50f528a5b9f2dbca6a3c20917d79e93e01e0) in a local merge. When [C039](../../research/claims/C039.md) landed, I moved the unpublished proof onto that main revision. All five new modules and the fourteen dependency modules from the first round were byte-identical across this change.

## Scope

- [Chains](../../formal/FrontierResearch/SelectorUnions/Chains.lean) proves the two coupled equations and stability under increasing sequences. [Cut](../../formal/FrontierResearch/SelectorUnions/Cut.lean) checks finite dependence and monotonicity. [Recovery](../../formal/FrontierResearch/SelectorUnions/Recovery.lean) recovers every closed value and proves the fixed point on all raw values.
- [Law](../../formal/FrontierResearch/SelectorUnions/Law.lean) proves the same predicate works before and after the N guard, assuming N ≠ K and w ≠ H for that comparison. The final theorem `noRule` also covers N = K. Its premises are closedness, negative-binder safety, the proper-subtree test and the two program typings. It denies [Algebra.Law](../../formal/FrontierResearch/Algebra/Law.lean) with both β and both η rules.
- [Control](../../formal/FrontierResearch/SelectorUnions/Control.lean) checks a positive and negative occurrence in one carrier. It preserves both projections and rejects their union. It checks an unsafe instantiation site and shows the guarded interpretation admits it. The program types are inhabited for X and P(X). The exclusion quantifies over every pair.
- Two internal read-only reviews covered the semantic proof and the mixed example against earlier results. Neither identified a gap. They supply no external assessment or priority claim. The note separates the proved exclusion from the open cases. No bounded search was used.

## Checks

Lean 4.33.1, Lake 5.0.0, Python 3.12.5. The isolated worktree has its own `formal/.lake`. I ran Lean checks sequentially with `LEAN_NUM_THREADS=1`. The scoped build and fresh kernel replay passed. The shared root has no import of these five files on this branch. Its separate check passed the 190-entry axiom inventory and kernel replay. The repository checks passed all 35 tooling tests and all 43 program comparisons in the existing E001. Those program comparisons concern the earlier package work.

```sh
export LEAN_NUM_THREADS=1
cd formal
lake build +FrontierResearch.SelectorUnions.Control
lake env leanchecker --fresh FrontierResearch.SelectorUnions.Control
cd ..
./formal/check.sh
python3.12 scripts/check.py --experiments
```

For each of the 54 public theorem declarations below I ran `#check` and `#print axioms` after importing `FrontierResearch.SelectorUnions.Control`. I read back the definitions of K, N, the reader, the policy, the recursion type, `Algebra.Law`, `Has` and `Conv`. No entry used `sorryAx`. Names are relative to `F17.SelectorUnions`.

| Exact axioms | Declarations |
| --- | --- |
| none | `into`, `stableClose`, `increasingAct`, `variance`, `lower`, `upper`, `pair` |
| propext | `ok`, `Control.valid`, `Control.safeN`, `Control.signs`, `Control.covered` |
| propext, Quot.sound | `limitAp`, `limitAct`, `finStep`, `finCut`, `finTag`, `finFirst`, `finSecond` |
| propext, Quot.sound | `closedCut`, `applied`, `atK`, `smaller`, `elsewhere`, `ground`, `nextCut` |
| propext, Quot.sound | `increasing`, `recover`, `recoverLimit`, `low`, `approximation`, `Control.site`, `Control.readerHas` |
| propext, Quot.sound | `Control.inhabited` |
| propext, Classical.choice, Quot.sound | `bound`, `attained`, `preserved`, `improved`, `coupled`, `stableU`, `inside` |
| propext, Classical.choice, Quot.sound | `coincide`, `fixedPoint`, `original`, `solution`, `recoveryBoth`, `policies`, `instantiate` |
| propext, Classical.choice, Quot.sound | `unrestricted`, `noRule`, `Control.separation`, `Control.outside`, `Control.exclusion`, `Control.guardedSite` |

The following extra checks in a temporary Lean file passed. They specialize the exclusion to the two inhabited signatures and check the literal carrier without the body helpers.

```lean
import FrontierResearch.SelectorUnions.Control

open F17 F17.SelectorUnions.Control

example : (∀ c r, Has 0 [] c (.arr N N) → Has 0 [] r (Interaction.recursion N (.var 0)) →
    ¬ Algebra.Law N c r) := fun _ _ p q => exclusion p q

example : (∀ c r, Has 0 [] c (.arr (P N) N) → Has 0 [] r (RType N) →
    ¬ Algebra.Law N c r) := fun _ _ p q => exclusion (f := P (.var 0)) p q

example : N = Ty.all (.arr (.arr (P (.arr ProperSubtree.Selector.K
    (.arr (.arr ProperSubtree.Selector.K (.arr (.var 0) (.var 0))) (.var 0)))) (.var 0))
    (.var 0)) := rfl
```

## SHA-256 at the proof revision

| Module | SHA-256 |
| --- | --- |
| Chains | `d920963990d7822bab41e67d389d3a187681160b5ba3489a1584fa8d7467caa1` |
| Control | `87f000197c2305497b81102b28b613594a565522c4c75e457b599f8a8f5bb9e6` |
| Cut | `ef2c2ffde5aa25a644a11b0435b308bea6d84a9cd3a58e17bf1463efa0e1059b` |
| Law | `846280f738fd56287f28ef81ed6516a2a9f27ef0a95947ba8fa1163dac2d8852` |
| Recovery | `5125356dfea0c45e6a767beee7f08a9fd97e08c0fdf57ccf89df4b122ffa335d` |

[Issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) records the final branch tip, the additional fresh replay of the shared root and the clean-clone check. The integrator owns the shared records, exports, audit and paper.
