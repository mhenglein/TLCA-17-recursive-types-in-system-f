# Verification of the mixed I and K result

13 December 2026 · 17-mixed-selectors · [issue 52](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/52) · [ordinary argument](../../notes/mixed-selectors.md)

| Revision | Commit |
| --- | --- |
| Verified main at start | [`deff940ad87dfbfa9c63485da4499af9533a0584`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/deff940ad87dfbfa9c63485da4499af9533a0584) |
| Released [issue 49](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/49) dependency | [`c8d586a384c058d3367e0e6d8bac7f5f6928dec9`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c8d586a384c058d3367e0e6d8bac7f5f6928dec9) |
| Joint theorem, boundary tests and N | [`475dad079266a3d7552601d35f202599419e351c`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/475dad079266a3d7552601d35f202599419e351c) |
| All eight modules including M | [`6977e7695cde8760e2d807c5c91db77fb76d820e`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/6977e7695cde8760e2d807c5c91db77fb76d820e) |

The worktree on `codex/tlca-17-mixed-selectors` started at verified main and advanced by fast-forward to the dependency. The two proof commits add only files under `formal/FrontierResearch/MixedSelectors/`. No change to the shared imports or audit. The handoff on issue 52 records the final documentation revision and clean checkout results.

## What was checked

- [Bounds](../../formal/FrontierResearch/MixedSelectors/Bounds.lean) proves the two family equations and stability under increasing unions. [Arrows](../../formal/FrontierResearch/MixedSelectors/Arrows.lean), [Tags](../../formal/FrontierResearch/MixedSelectors/Tags.lean) and [Recovery](../../formal/FrontierResearch/MixedSelectors/Recovery.lean) prove finite dependence, monotonicity, token recovery and the exact fixed point. Equality of the bounds is needed only on closed inputs.
- [Law](../../formal/FrontierResearch/MixedSelectors/Law.lean) checks both literals before and after adding the guard. This comparison assumes a carrier distinct from both literals and a guard value distinct from the greatest value. The final theorem `noRule` handles both root exceptions. It uses closedness, safety of negative binders, coverage and two closed typings. Its conclusion refutes [Algebra.Law](../../formal/FrontierResearch/Algebra/Law.lean) with Y, g and p open, the actual identity, the recursive map and both β and both η rules.
- [Boundary](../../formal/FrontierResearch/MixedSelectors/Boundary.lean) checks both projections and rejects their arbitrary union. It shows the key-only cut loses an observation that the joint cut recovers. Combining the two old predicates fails actual candidate admission at each literal.
- [Control](../../formal/FrontierResearch/MixedSelectors/Control.lean) verifies both signs of both components, safety and earlier scope failures for N. It tests a typed, compound, two-variable instantiation under binders on an unsafe receiver. Both programs have inhabitants at X and P(X). N is propositionally false.
- [Inhabited](../../formal/FrontierResearch/MixedSelectors/Inhabited.lean) checks the same four signs, safety and scope failures for M. It types a closed inhabitant of M and both programs at G(X) = ∀Z.Z→(X→Z)→Z. It checks the constructor on zero and on some applied to a free variable. Both exclusion results quantify over every pair with the stated typings.
- These are unbounded Lean proofs. No selector search, random seed or experimental cutoff was used. The repository's existing experiment concerns an earlier package test.

## Commands and results

Lean 4.33.1, Lake 5.0.0, Python 3.12.5. All Lean commands ran sequentially with one worker in this worktree's own `formal/.lake`. The scoped build and fresh kernel replay passed at `6977e76`. The unchanged shared root passed its separate 190-declaration audit and fresh replay at `475dad0`. The root includes neither the single K modules nor the eight new ones here.

```sh
export LEAN_NUM_THREADS=1
cd formal
lake build +FrontierResearch.MixedSelectors.Inhabited
lake env leanchecker --fresh FrontierResearch.MixedSelectors.Inhabited
cd ..
./formal/check.sh
python3.12 scripts/check.py --experiments
```

The repository checks passed all 35 tooling tests and all 43 E001 program checks (615 contractions, limit 20,000). The first link check ran before this record existed. After adding it the link check passed.

After committing, use an unused output path outside a clean checkout for `python3.12 scripts/reproduce.py --output "$out"`. This runs the repository checks and registered experiments in a clean clone. The formal field for that command is `NOT_RUN`. The Lean commands above check the proof separately.

## Exact type checks

The following eleven additional checks elaborated after building the scoped target. Save the block to a temporary Lean file and run `lake env lean "$file"` from `formal/`. These check the literal type trees, three source specializations and general open typing in either policy with the actual type argument interpretation. The last check verifies the propositional interpretation of M for every assignment.

Two internal read-only reviews covered the generic proof and the examples. One reading questioned the index in `readM`. [Scott.inZero](../../formal/FrontierResearch/Scott/Case.lean) inserts its parameter verbatim under its own type abstraction. In the context Y,Z the result variable Z has index 0 and Y has index 1. The checks below expand the expression, type `inZero (.var 1)` at G(Y) and refute that typing for `inZero (.var 0)` in every term context. These checks resolve the objection. No external review is claimed.

```lean
import FrontierResearch.MixedSelectors.Inhabited
open F17 F17.MixedSelectors.Control

example : (∀ c r, Has 0 [] c (.arr N N) → Has 0 [] r (Interaction.recursion N (.var 0)) →
    ¬ Algebra.Law N c r) := fun _ _ p q => exclusion p q

example : (∀ c r, Has 0 [] c (.arr (P N) N) → Has 0 [] r (RType N) →
    ¬ Algebra.Law N c r) := fun _ _ p q => exclusion (f := P (.var 0)) p q

example : N = Ty.all (.arr (.arr (P (.arr I (.arr ProperSubtree.Selector.K
    (.arr (.arr I (.arr ProperSubtree.Selector.K (.arr (.var 0) (.var 0)))) (.var 0))))) (.var 0))
    (.var 0)) := rfl

example {n c a} (o : Ty.ok 0 n) (d : MixedSelectors.free n)
    (g : Diagonal.check true n) (z : ProperSubtree.covers MixedSelectors.scope true n)
    (p : Has 0 [] c (.arr a n)) {k Γ m t} (v : Has k Γ m t) {τ σ ρ}
    (l : Diagonal.legal τ) (r : Pure.Model.Valid ρ) :
    ∀ W, (W = MixedSelectors.policy ∨
      W = ProperSubtree.add MixedSelectors.policy n (Diagonal.start n c)) →
      Diagonal.agrees W τ σ → Diagonal.matchesEnv W σ Γ ρ →
      Diagonal.holds W t σ (Diagonal.val m (Diagonal.coded τ) ρ) := by
  have h := MixedSelectors.policies o d g z p
  rintro W (rfl|rfl) u w
  · exact SelectorUnions.unrestricted h.1 v l u r w
  · exact SelectorUnions.unrestricted h.2.2 v l u r w

open F17.MixedSelectors.Inhabited
example : M = Ty.all (.arr (.arr (P (.arr I (.arr ProperSubtree.Selector.K
    (.arr (.arr I (.arr ProperSubtree.Selector.K (.arr (.var 0) (.var 0)))) (.var 0))))) (.var 0))
    (.arr (.var 0) (.var 0))) := rfl

example : Scott.G (.var 0) = .all (.arr (.var 0) (.arr (.arr (.var 1) (.var 0)) (.var 0))) := rfl

example : Has 0 [] seed M ∧ Has 0 [] codeM (.arr (Scott.G M) M) ∧
    Has 0 [] readM (Interaction.recursion M (Scott.G (.var 0))) ∧
    ∀ c r, Has 0 [] c (.arr (Scott.G M) M) →
      Has 0 [] r (Interaction.recursion M (Scott.G (.var 0))) → ¬ Algebra.Law M c r :=
  ⟨seedHas,codeHas,readHas,fun _ _ p v => MixedSelectors.Inhabited.exclusion p v⟩

example : Scott.inZero (.var 1) = Tm.gen (.lam (.var 0)
    (.lam (.arr (.var 1) (.var 0)) (.var 1))) := rfl

example (Γ : List Ty) : Has 1 Γ (Scott.inZero (.var 1)) (Scott.G (.var 0)) := by
  have z : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have y : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  exact .gen (.lam z (.lam ⟨y,z⟩ (.var rfl)))

example (Γ : List Ty) : ¬ Has 1 Γ (Scott.inZero (.var 0)) (Scott.G (.var 0)) := by
  intro p
  cases p with
  | gen h =>
    cases h with
    | lam _ a => cases a

example (σ : Truth.Assignment) : Truth.means M σ :=
  Truth.typing seedHas (by intro i b e; simp at e)
```

## Axiom readback

For every public theorem declared in the eight files I ran `#check` and `#print axioms` under the scoped import. I compared the 99 names with the sources and checked each output. I also read back the carrier, program, policy, recursion, law, typing and conversion definitions. None of the proofs used `sorryAx` or axioms outside the three standard ones shown. Names below are relative to `F17.MixedSelectors`.

| Exact axioms | Declarations |
| --- | --- |
| none | `disjoint`, `unique`, `atO`, `increasingAct`, `same`, `variance` |
| none | `lower`, `upper`, `bounds`, `wrapBelow`, `arrowsBelow`, `wrapGrows` |
| none | `belowMix`, `closedAct`, `outside`, `own`, `meaning`, `Control.freeN` |
| propext | `Inhabited.valid`, `Inhabited.safeM`, `Inhabited.signs`, `shape`, `Control.valid`, `Control.safeN` |
| propext | `Control.signs`, `Control.covered`, `Control.legalTags` |
| propext, Quot.sound | `Inhabited.seedHas`, `Inhabited.readHas`, `limitAct`, `finWrap`, `finArrows`, `evalWrap` |
| propext, Quot.sound | `evalArrows`, `wrapClosed`, `arrowsClosed`, `arrowsGrows`, `wrapGround`, `arrowsGround` |
| propext, Quot.sound | `wrapRecovers`, `arrowsRecovers`, `finMix`, `closedMix`, `growsMix`, `atComponent` |
| propext, Quot.sound | `atFree`, `finCut`, `finTag`, `closedCut`, `smaller`, `atSlot` |
| propext, Quot.sound | `elsewhere`, `ground`, `nextCut`, `increasing`, `recover`, `recoverLimit` |
| propext, Quot.sound | `low`, `approximation`, `Boundary.finPulse`, `Boundary.closedPulse`, `Boundary.atPulse`, `Boundary.offPulse` |
| propext, Quot.sound | `Boundary.pulsePasses`, `Boundary.pulseFails`, `Boundary.idPasses`, `Boundary.firstPasses`, `Control.site`, `Control.readerHas` |
| propext, Quot.sound | `Control.inhabited` |
| propext, Classical.choice, Quot.sound | `Inhabited.outside`, `Inhabited.codeHas`, `Inhabited.codeActs`, `Inhabited.inhabited`, `Inhabited.exclusion`, `preserved` |
| propext, Classical.choice, Quot.sound | `improved`, `coupled`, `stableU`, `inside`, `coincide`, `fixedPoint` |
| propext, Classical.choice, Quot.sound | `original`, `guarded`, `recoveryBoth`, `repair`, `ready`, `policies` |
| propext, Classical.choice, Quot.sound | `noRule`, `Boundary.selectorTest`, `Boundary.keyLoss`, `Boundary.oldLiteral`, `Boundary.gap`, `Boundary.literalFailure` |
| propext, Classical.choice, Quot.sound | `Boundary.substitutionFailure`, `Control.outside`, `Control.exclusion`, `Control.siteAt`, `Control.checkedSite` |

## Source hashes

| Module | SHA-256 |
| --- | --- |
| [Arrows](../../formal/FrontierResearch/MixedSelectors/Arrows.lean) | `0be11813ab662798040eaa2fed298f5851d389ae2b7dcfeeaea055533cbfe31c` |
| [Boundary](../../formal/FrontierResearch/MixedSelectors/Boundary.lean) | `13f7211f9da13ed9d9c359552b905b167a6a3c678eca5ad4649ab38fd362d1ed` |
| [Bounds](../../formal/FrontierResearch/MixedSelectors/Bounds.lean) | `418b8fdf34db2277d7be2e779d9726f53ce5bc9665ef6875ae2470ef5fafc6ed` |
| [Control](../../formal/FrontierResearch/MixedSelectors/Control.lean) | `aab3d6816eb3da48ba5ff344f7527bdaf17831dba810f02dd60c0133b33e79b2` |
| [Inhabited](../../formal/FrontierResearch/MixedSelectors/Inhabited.lean) | `d8470c73487d443ba439c65ae0a721eec476eaff927778887a977552d70d4165` |
| [Law](../../formal/FrontierResearch/MixedSelectors/Law.lean) | `614b2ed5e43d09ccf408fb767293f5cf855acd030a8833181f0f7c2fbed592b1` |
| [Recovery](../../formal/FrontierResearch/MixedSelectors/Recovery.lean) | `a30e249222250a5c93032fdf4d100c4a953d494241ac2c28de06e9f8780d49cd` |
| [Tags](../../formal/FrontierResearch/MixedSelectors/Tags.lean) | `a1afdee1ba3dacec18f5025a55ae1fcde8bcce104f2c8691facb99a1d79cd2ff` |
