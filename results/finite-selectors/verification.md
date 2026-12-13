# Verification of the finite selector theorem

13 December 2026 · session 17-finite-selectors · [issue 57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57) · [ordinary argument](../../notes/finite-selectors.md)

| Revision | Commit |
| --- | --- |
| Verified main at start | [`deff940ad87dfbfa9c63485da4499af9533a0584`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/deff940ad87dfbfa9c63485da4499af9533a0584) |
| Released #52, including #49 | [`0a85e3c44b848691dbf85c03fbfea62bc01ecc21`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0a85e3c44b848691dbf85c03fbfea62bc01ecc21) |
| Core theorem and proof | [`25b8cee4adb824ee7a6e810976a0926bf05a7277`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/25b8cee4adb824ee7a6e810976a0926bf05a7277) |
| All eleven modules | [`99b20b558cd1afc95c251de7b98ce63ccec0ddf4`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/99b20b558cd1afc95c251de7b98ce63ccec0ddf4) |

Worktree `tlca-17-finite-selectors/TLCA-17-recursive-types-in-system-f` on `codex/tlca-17-finite-selectors`. The clean starting branch advanced from main to the released dependency by fast-forward. The shared imports, audit and dependencies remain unchanged. While the checks ran, [main advanced](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0edce84364420a300a5dbde955aaedfadb403841) to `0edce84364420a300a5dbde955aaedfadb403841`, including #49 but still lacking #52. This branch stays on the released #52 dependency. Issue 57 records the final tip and clean clone results.

## Statements

- [Spine](../../formal/FrontierResearch/FiniteSelectors/Spine.lean) defines the arities, the meaning at any policy, and a fresh tag avoiding every listed type and a further type. Its list test has exactly the requested arity. There is no assumption of a nonempty list or a positive arity.
- [Bounds](../../formal/FrontierResearch/FiniteSelectors/Bounds.lean) forms both predicate families. [Arrows](../../formal/FrontierResearch/FiniteSelectors/Arrows.lean) uses the one-arrow lemma from #52. [Tags](../../formal/FrontierResearch/FiniteSelectors/Tags.lean) checks finite dependence and exact tags. [Recovery](../../formal/FrontierResearch/FiniteSelectors/Recovery.lean) proves inclusion, increasing depth, recovery of every closed value and a fixed point on all raw values.
- [Law](../../formal/FrontierResearch/FiniteSelectors/Law.lean) proves admission before and after the guard and exclusion for arbitrary finite lists. The comparison assumes a carrier outside the restricted tags and w distinct from the greatest value. The law covers the root exceptions separately. The final theorem infers a finite set from the syntax of the carrier. It requires closedness, negative-binder safety, the signed subtree condition and the two closed typings. It denies [Algebra.Law](../../formal/FrontierResearch/Algebra/Law.lean) with both maps and all term and type βη rules.
- [Sets](../../formal/FrontierResearch/FiniteSelectors/Sets.lean) checks that reordering and repetition leave the policy and cuts unchanged. [Carrier](../../formal/FrontierResearch/FiniteSelectors/Carrier.lean) checks the arities at both signs for every list. [Programs](../../formal/FrontierResearch/FiniteSelectors/Programs.lean) checks an inhabitant of each carrier and both programs at G, plus two constructor conversions. The exclusion applies to all pairs.
- [Boundary](../../formal/FrontierResearch/FiniteSelectors/Boundary.lean) checks the empty list, two projections and their union, a missing observation at an empty tag and a value at zero whose admission depends exactly on arity three. [Control](../../formal/FrontierResearch/FiniteSelectors/Control.lean) checks the failed combination with the old zero predicate, repetitions, the mixed sample, and an actual application with four different holes under two binders.

The generic mathematical proof and the example family received separate internal read-only readings. The empty intersection concern is resolved by including the uncut value h in the common branch. Repeated list entries do not lead to different predicates at the same tag. There is no external review or priority claim.

## Replaying

Lean 4.33.1 and Lake 5.0.0, with an isolated `formal/.lake` and one worker. Python 3.12.5 for repository checks and reproduction. The Lean project has no package dependencies. No selector result relies on a bounded experiment, a seed or a search threshold.

```sh
export LEAN_NUM_THREADS=1
cd formal
lake build +FrontierResearch.FiniteSelectors.Control
lake env leanchecker --fresh FrontierResearch.FiniteSelectors.Control
cd ..
./formal/check.sh
python3.12 scripts/check.py --experiments
```

The scoped build and fresh kernel replay of all eleven modules and their imports passed at `99b20b5`. The unchanged root separately passed the 190-declaration inventory, kernel check and fresh replay at `25b8cee`. The repository checks passed all 35 tooling tests. The existing E001 package experiment passed all 43 program checks (615 contractions, limit 20,000). E001 is separate from the selector proofs.

For clean reproduction run `python3.12 scripts/reproduce.py --output "$out"` on the final committed revision with a new directory outside the worktree. Its formal field is `NOT_RUN`. The Lean checks above run separately. The shared root on this branch imports none of #49, #52 or #57.

## Additional exact statements

Save this block to a temporary file and run `lake env lean "$file"` from `formal/`. It checks the literal type expressions, typings and universal exclusions, unrestricted typing before and after the guard, an excluded shape and boundary lists.

```lean
import FrontierResearch.FiniteSelectors.Control
open F17 F17.FiniteSelectors F17.FiniteSelectors.Carrier

example : sel 0 = Diagonal.vv ∧ sel 1 = I ∧ sel 2 = ProperSubtree.Selector.K ∧
    sel 3 = .all (.arr (.var 0) (.arr (.var 0) (.arr (.var 0) (.var 0)))) :=
  ⟨rfl,rfl,rfl,rfl⟩

example : line [0,1,2,3] 0 =
    .arr Diagonal.vv (.arr I (.arr ProperSubtree.Selector.K (.arr (sel 3) (.var 0)))) := rfl

example (J) : M J = Ty.all (.arr (.arr (P (.arr (line J 0) (line J 0))) (.var 0)) (.var 0)) :=
  rfl

example : Scott.G (.var 0) = .all (.arr (.var 0) (.arr (.arr (.var 1) (.var 0)) (.var 0))) :=
  rfl

example (J) : Has 0 [] (Programs.seed J) (M J) ∧
    Has 0 [] (Programs.codeM J) (.arr (Scott.G (M J)) (M J)) ∧
    Has 0 [] (Programs.readM J) (Interaction.recursion (M J) (Scott.G (.var 0))) ∧
    ∀ c r, Has 0 [] c (.arr (Scott.G (M J)) (M J)) →
      Has 0 [] r (Interaction.recursion (M J) (Scott.G (.var 0))) → ¬ Algebra.Law (M J) c r :=
  ⟨Programs.seedHas J,Programs.codeHas J,Programs.readHas J,
    fun _ _ p q => Programs.excluded J p q⟩

example (J) (σ : Truth.Assignment) : Truth.means (M J) σ :=
  Truth.typing (Programs.seedHas J) (by intro i b e; simp at e)

example {D} (o : Ty.ok 0 D) (g : Diagonal.check true D)
    (z : ProperSubtree.covers (fun _ t => ∃ j, t = sel j) true D) :
    ∀ c r, Has 0 [] c (.arr (P D) D) → Has 0 [] r (RType D) → ¬ Algebra.Law D c r :=
  fun _ _ p q => noRule (f := P (.var 0)) o g z p q

example {D} (o : Ty.ok 0 D) (g : Diagonal.check true D)
    (z : ProperSubtree.covers selectors true D) :
    ∀ c r, Has 0 [] c (.arr D D) → Has 0 [] r (Interaction.recursion D (.var 0)) →
      ¬ Algebra.Law D c r := fun _ _ p q => noRule o g z p q

example {J D c a} (o : Ty.ok 0 D) (d : free J D) (g : Diagonal.check true D)
    (z : ProperSubtree.covers (scope J) true D) (p : Has 0 [] c (.arr a D))
    {k Γ m t} (v : Has k Γ m t) {τ σ ρ} (l : Diagonal.legal τ) (r : Pure.Model.Valid ρ) :
    ∀ W, (W = policy J ∨ W = ProperSubtree.add (policy J) D (Diagonal.start D c)) →
      Diagonal.agrees W τ σ → Diagonal.matchesEnv W σ Γ ρ →
      Diagonal.holds W t σ (Diagonal.val m (Diagonal.coded τ) ρ) := by
  have h := policies o d g z p
  rintro W (rfl|rfl) u w
  · exact SelectorUnions.unrestricted h.1 v l u r w
  · exact SelectorUnions.unrestricted h.2.2 v l u r w

example : ¬ ProperSubtree.covers selectors true (.arr (.arr I I) I) := by
  intro p
  obtain ⟨j,e⟩ := p.1.1 ⟨(shape 1).1,(shape 1).1⟩
  cases e

example : (∀ j ∈ [0,1,2,3], ∀ s, ∀ (f : Pure.Model.D) (xs : List Pure.Model.D),
    xs.length = s → inputs Pure.Model.Closed xs → ∀ n,
    act (cut [0,1,2,3] (n+1) s f) (sel j) xs =
      cut [0,1,2,3] n j (act f (sel j) (xs.map (cut [0,1,2,3] n j)))) :=
  fun _ h s f _ l c n => atSlot h n s f l c

example : Has 0 [] (Programs.seed []) (M []) ∧
    Has 0 [] (Programs.seed [0]) (M [0]) ∧ Has 0 [] (Programs.seed [3]) (M [3]) ∧
    Has 0 [] (Programs.seed [0,2]) (M [0,2]) ∧
    Has 0 [] (Programs.seed [3,0,3]) (M [3,0,3]) ∧
    Has 0 [] (Programs.seed [1,2,3]) (M [1,2,3]) ∧
    Has 0 [] (Programs.seed [0,1,2,3]) (M [0,1,2,3]) :=
  ⟨Programs.seedHas _,Programs.seedHas _,Programs.seedHas _,Programs.seedHas _,
    Programs.seedHas _,Programs.seedHas _,Programs.seedHas _⟩
```

## Statement and axiom readback

I ran `#check` and `#print axioms` for all 117 public theorem names under the scoped import. The names were matched against the sources. I checked the arities, candidate tests, policy, sign coverage, carrier and program definitions, the recursive type and open equation, and the constructors of `Has` and `Conv`. The 12 extra examples above elaborated separately from the theorem inventory. The names below are relative to `F17.FiniteSelectors`. No proof used `sorryAx` or axioms outside the three shown.

| Exact axioms | Declarations |
| --- | --- |
| none | `arrowsBelow`, `same`, `variance`, `lower`, `upper`, `bounds` |
| none | `Carrier.stillOpen`, `Carrier.coversBare`, `outside`, `monoRun`, `incAct`, `closedRun` |
| none | `belowMix` |
| propext | `Carrier.openLine`, `Carrier.distinct`, `Carrier.freeM`, `own`, `available`, `injective` |
| propext, Quot.sound | `finArrows`, `evalArrows`, `arrowsClosed`, `arrowsGrows`, `arrowsGround`, `arrowsRecovers` |
| propext, Quot.sound | `Boundary.emptyMix`, `Boundary.emptyCut`, `Boundary.emptyControl`, `Boundary.cont`, `Boundary.closedFirst`, `Boundary.onFirst` |
| propext, Quot.sound | `Boundary.onLast`, `Boundary.firstPasses`, `Boundary.lastPasses`, `Boundary.keyLoss`, `Boundary.finPulse`, `Boundary.closedPulse` |
| propext, Quot.sound | `Boundary.onPulse`, `Boundary.offPulse`, `Boundary.pulseTest`, `Carrier.okLine`, `Carrier.lifted`, `Carrier.checkLine` |
| propext, Quot.sound | `Carrier.coversLine`, `Carrier.valid`, `Carrier.safeM`, `Carrier.signs`, `Carrier.covered`, `Carrier.sameSet` |
| propext, Quot.sound | `Carrier.outside`, `Control.legalTags`, `Control.site`, `sizeBound`, `restrict`, `bounded` |
| propext, Quot.sound | `Programs.seedHas`, `Programs.readHas`, `ground`, `nextCut`, `increasing`, `recover` |
| propext, Quot.sound | `recoverLimit`, `runGround`, `sameBounds`, `samePolicy`, `sameCut`, `spineShape` |
| propext, Quot.sound | `shape`, `limitRun`, `limitAct`, `bottomAct`, `finiteList`, `finMix` |
| propext, Quot.sound | `closedMix`, `growsMix`, `atComponent`, `atFree`, `finCut`, `finTag` |
| propext, Quot.sound | `closedCut`, `smaller`, `atSlot`, `elsewhere` |
| propext, Classical.choice, Quot.sound | `Boundary.unionFailure`, `Boundary.cross`, `preserved`, `improved`, `coupled`, `stableU` |
| propext, Classical.choice, Quot.sound | `inside`, `Carrier.exclusion`, `Control.siteAt`, `Control.checkedSite`, `Control.activated`, `Control.outside` |
| propext, Classical.choice, Quot.sound | `Control.repeatTest`, `Control.zeroTest`, `Control.staleFailure`, `original`, `guarded`, `recoveryBoth` |
| propext, Classical.choice, Quot.sound | `repair`, `ready`, `policies`, `finiteNoRule`, `noRule`, `Programs.codeHas` |
| propext, Classical.choice, Quot.sound | `Programs.codeActs`, `Programs.inhabited`, `Programs.excluded`, `low`, `approximation`, `coincide` |
| propext, Classical.choice, Quot.sound | `fixedPoint`, `fresh`, `spineTest`, `meaning` |

## Source hashes

| Module | SHA-256 |
| --- | --- |
| [Arrows](../../formal/FrontierResearch/FiniteSelectors/Arrows.lean) | `bb9a6e984113e6f4159267f0137047de58e97e67aac9993bde8c175be529771e` |
| [Boundary](../../formal/FrontierResearch/FiniteSelectors/Boundary.lean) | `4ab07139eda66b79f14816a7341de5b4255a3c0d0a6483082df5abc288355fa5` |
| [Bounds](../../formal/FrontierResearch/FiniteSelectors/Bounds.lean) | `ee3588522c87aa7de11b58a1a7b768a4e607ac4cdac5e0f0ce082df38fbe755a` |
| [Carrier](../../formal/FrontierResearch/FiniteSelectors/Carrier.lean) | `3245848f9439826635d907c4b84e8bffb6089ffdb0ccd107f49fa0fe4108c079` |
| [Control](../../formal/FrontierResearch/FiniteSelectors/Control.lean) | `61752638dc8baf7e4a1ecbc78019f044c73a935db0f8483b2546a23dea9e3496` |
| [Law](../../formal/FrontierResearch/FiniteSelectors/Law.lean) | `0e0be6d8742da4c45386d658448d6647b5c16674023ee611968e0a5d57328deb` |
| [Programs](../../formal/FrontierResearch/FiniteSelectors/Programs.lean) | `c57619b75d8b0b8a296ca4f729a3700fd19e7b0d10bfbde4ab8538c70cf786e9` |
| [Recovery](../../formal/FrontierResearch/FiniteSelectors/Recovery.lean) | `a472f565d4c30a05433b0827f9e6925d57605dd283f71dc1632ce5f2efe131ee` |
| [Sets](../../formal/FrontierResearch/FiniteSelectors/Sets.lean) | `93f2b326fb5bd963962642c9a1351cf3d4e3f0dfb265b973ade281a9a3e1eeb2` |
| [Spine](../../formal/FrontierResearch/FiniteSelectors/Spine.lean) | `4addf2d58f341afd2eb2607a77159c996401f3cc441bfb07433ad1ee2237f0e2` |
| [Tags](../../formal/FrontierResearch/FiniteSelectors/Tags.lean) | `2c27ceca828b020c82d35fa9bd57fec2f8a074e0d36f06759939fbe5f6b89b4b` |
