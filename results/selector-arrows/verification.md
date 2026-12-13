# Verification of the selector and arrow theorem

13 December 2026 · 17-selector-arrows · [issue 59](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/59) · [ordinary proof](../../notes/selector-arrows.md)

**Lean checked the exclusion, the exact substitution condition, and the inhabited case.** The scoped build, all 101 statement and axiom checks, 16 additional examples and fresh kernel replay passed.

| Revision | Commit |
| --- | --- |
| Verified main at start | [`a3704a0b69d6427080c7dc19da27f867f9526294`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a3704a0b69d6427080c7dc19da27f867f9526294) |
| Released #57 | [`aeb450b048cda04c93fee6cfa046313eb4097e5f`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/aeb450b048cda04c93fee6cfa046313eb4097e5f) |
| Dependency join on the scoped branch | [`03b980467e9f86e94dad7c16709c2a8c0916fe05`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/03b980467e9f86e94dad7c16709c2a8c0916fe05) |
| General theorem | [`1a7e08bb33ad81ac4425f2fd7524cb6dc0933ae4`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1a7e08bb33ad81ac4425f2fd7524cb6dc0933ae4) |
| All ten modules | [`bc83aede88a816bcc83c0877e191b5df173582d9`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bc83aede88a816bcc83c0877e191b5df173582d9) |

The worktree is `tlca-17-selector-arrows/TLCA-17-recursive-types-in-system-f` on `codex/tlca-17-selector-arrows`. The join preserves both parents and adds the 13 files from [#57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57) unchanged to the main base. Review the new work from `03b9804`. The shared audit, root imports, records and paper are unchanged. The issue records the final documentation commit and clean reproduction.

## Checks of meaning

- [Tree](../../formal/FrontierResearch/SelectorArrows/Tree.lean) parses the grammar with a total structural function. `parse_eq` checks both directions. `memTags`, `rootFree` and `listed` identify exactly the represented proper subtrees, exclude the carrier and prove coverage of all listed descendants. The root may itself be generated.
- [Bounds](../../formal/FrontierResearch/SelectorArrows/Bounds.lean) quantifies over families on every tree. [Tags](../../formal/FrontierResearch/SelectorArrows/Tags.lean) uses the common branch at selector nodes and the domain and result cuts at arrow nodes. [Recovery](../../formal/FrontierResearch/SelectorArrows/Recovery.lean) proves finite observation recovery, increase, agreement on closed values and the full predicate fixed point. It requires only increasing unions in the stability hypothesis.
- [Law](../../formal/FrontierResearch/SelectorArrows/Law.lean) checks literal equality before and after adding the guard at a free carrier with w ≠ H. The same cuts recover closed values in both policies. `repair` compares both signs through arbitrary holes. `policies` proves both self-admissions for the actual constructor. The final `noRule` requires a closed carrier, negative-binder safety, coverage and the two closed typings. Its conclusion denies [Algebra.Law](../../formal/FrontierResearch/Algebra/Law.lean) under Y, g and p, retaining both maps and term and type βη.
- [Admission](../../formal/FrontierResearch/SelectorArrows/Admission.lean) proves necessity for accepts(W,V) with arbitrary V and this particular W. It proves equivalence with Nested(J) for V = W and for V obtained by the stated guard. In the second equivalence W still constrains assignments. Self-admission of the guarded policy separately uses the actual constructor and carrier hypotheses.
- [Carrier](../../formal/FrontierResearch/SelectorArrows/Carrier.lean) proves the two-sign equivalence for every signed scope. [Programs](../../formal/FrontierResearch/SelectorArrows/Programs.lean) checks all three closed inhabitants at G, the constructor on zero and an open successor, and the failure of the rule for every typed pair. The term `readM` witnesses a typing only.
- [Boundary](../../formal/FrontierResearch/SelectorArrows/Boundary.lean) rejects a policy frozen at the previous I predicate. [Control](../../formal/FrontierResearch/SelectorArrows/Control.lean) checks the 14 tag entries, two typed compound instances, and semantic admission with the explicit constructor guard. The same tree is also supplied by one variable. Two lists differing only by S₃→S₃ give different I tests. A list containing only the whole arrow loses admission. The safe type ∀Z.(I→Z)→Z tests the limit of this grammar.

Two internal read-only reviews checked the construction and the example. The final replay and readback cover the computational parser and all controls. The reviews did not run their own Lean processes. The scope comparison in Lean is exactly `Carrier.outside`, `Control.outside` and `Control.extendsPrevious`. No external review or general TLCA solution is claimed.

## Replay commands

Use Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Lake 5.0.0 and Python 3.12.5 for the repository commands. The shared formal wrapper used the system Python 3.9.6. Build inside a separate checkout with private `formal/.lake` outputs. Run the following from the repository root.

```sh
export LEAN_NUM_THREADS=1
cd formal
lake build +FrontierResearch.SelectorArrows.Control
lake env leanchecker --fresh FrontierResearch.SelectorArrows.Control
cd ..
./formal/check.sh
python3.12 scripts/check.py --experiments
```

The scoped build at `bc83aed` reported 219 jobs. The shared root imports #49 and #52. The scoped commands cover #59 and its imports including the required parts of #57. The shared check cannot substitute for them.

The separate shared check passed all 223 declarations, kernel checking and fresh replay of the root and its imports. The repository check passed 35 tooling tests. Two preliminary link checks failed while the verification file was missing and then while the arrow formula resembled a Markdown link. Adding the record and using parentheses in the formula repaired both checks.

Both registered experiments passed under their 60 second limits. [E001](../../experiments/records/E001.md) matched 43 checks in 615 contractions. [E002](../../experiments/records/E002.md) matched 84 checks in 1,528 contractions and 47,087 untyped visits. The limits were 20,000 contractions each and 100,000 visits for E002. Exhaustion would be UNKNOWN. These experiments concern other concrete programs.

Run `python3.12 scripts/reproduce.py --output "$out"` at the final clean committed checkout with a new output directory outside the worktree. Its default formal field is `NOT_RUN`. The Lean commands above run separately. No bounded search, seed or resource cutoff contributes to the mathematical result.

## Additional exact statements

Save the following block as a temporary file. From `formal/`, run `LEAN_NUM_THREADS=1 lake env lean "$file"`. These checks cover the literal types, the inhabitant of C, the open law, all pairs at G, the specializations at P and X, unrestricted open typing in both policies, generated carrier roots, zero and seven, a missing child on either side, and failure of binary union at I→K in the actual sample.

```lean
import FrontierResearch.SelectorArrows.Control
open F17 F17.SelectorArrows F17.SelectorArrows.Carrier
open F17.FiniteSelectors (sel)

example : ty (.atom 0) = Diagonal.vv ∧ ty (.atom 1) = I ∧
    ty (.atom 2) = ProperSubtree.Selector.K ∧
    ty Control.sample = .arr (.arr I ProperSubtree.Selector.K) (.arr (sel 3) (sel 3)) :=
  ⟨rfl,rfl,rfl,rfl⟩

example : Has 0 [] (.lam (ty Control.left) (.lam (sel 3) (.var 0))) (ty Control.sample) :=
  .lam (shape Control.left).1 (.lam (shape (.atom 3)).1 (.var rfl))

example (i) : M i = Ty.all (.arr (.arr (P (.arr (.arr (ty i) (.var 0))
    (.arr (ty i) (.var 0)))) (.var 0)) (.var 0)) := rfl

example : Scott.G (.var 0) = .all (.arr (.var 0) (.arr (.arr (.var 1) (.var 0)) (.var 0))) :=
  rfl

example (i) : Has 0 [] (Programs.seed i) (M i) ∧
    Has 0 [] (Programs.codeM i) (.arr (Scott.G (M i)) (M i)) ∧
    Has 0 [] (Programs.readM i) (Interaction.recursion (M i) (Scott.G (.var 0))) ∧
    ∀ c r, Has 0 [] c (.arr (Scott.G (M i)) (M i)) →
      Has 0 [] r (Interaction.recursion (M i) (Scott.G (.var 0))) → ¬ Algebra.Law (M i) c r :=
  ⟨Programs.seedHas i,Programs.codeHas i,Programs.readHas i,
    fun _ _ p q => Programs.excluded i p q⟩

example (i) (σ : Truth.Assignment) : Truth.means (M i) σ :=
  Truth.typing (Programs.seedHas i) (by intro i b e; simp at e)

example {D} (o : Ty.ok 0 D) (g : Diagonal.check true D)
    (z : ProperSubtree.covers (fun _ t => ∃ j, t = ty j) true D) :
    ∀ c r, Has 0 [] c (.arr (P D) D) → Has 0 [] r (RType D) → ¬ Algebra.Law D c r :=
  fun _ _ p q => noRule (f := P (.var 0)) o g z p q

example {D} (o : Ty.ok 0 D) (g : Diagonal.check true D)
    (z : ProperSubtree.covers members true D) :
    ∀ c r, Has 0 [] c (.arr D D) → Has 0 [] r (Interaction.recursion D (.var 0)) →
      ¬ Algebra.Law D c r := fun _ _ p q => noRule o g z p q

example {D c a} (o : Ty.ok 0 D) (g : Diagonal.check true D)
    (z : ProperSubtree.covers members true D) (p : Has 0 [] c (.arr a D))
    {k Γ m t} (v : Has k Γ m t) {τ σ ρ} (l : Diagonal.legal τ) (r : Pure.Model.Valid ρ) :
    ∀ W, (W = policy (tags D) ∨ W = ProperSubtree.add (policy (tags D)) D (Diagonal.start D c)) →
      Diagonal.agrees W τ σ → Diagonal.matchesEnv W σ Γ ρ →
      Diagonal.holds W t σ (Diagonal.val m (Diagonal.coded τ) ρ) := by
  have h := policies o g z p
  rintro W (rfl|rfl) u w
  · exact SelectorUnions.unrestricted h.1 v l u r w
  · exact SelectorUnions.unrestricted h.2.2 v l u r w

example (i) {c r a f} (p : Has 0 [] c (.arr a (ty i)))
    (v : Has 0 [] r (Interaction.recursion (ty i) f)) : ¬ Algebra.Law (ty i) c r :=
  noRule (shape i).1 ((shape i).2 true) (descendants i true) p v

example : tags (ty (.arr (.atom 0) (.atom 7))) = [.atom 0,.atom 7] ∧ tags I = [] := ⟨rfl,rfl⟩

example : Has 0 [] (Programs.seed (.arr (.atom 1) (.atom 2))) (M (.arr (.atom 1) (.atom 2))) ∧
    Has 0 [] (Programs.seed (.arr (.atom 0) (.atom 7))) (M (.arr (.atom 0) (.atom 7))) :=
  ⟨Programs.seedHas _,Programs.seedHas _⟩

example : ¬ ProperSubtree.accepts (policy [Control.left,.atom 2]) Diagonal.full := by
  intro k
  have h := (children (a := .atom 1) (b := .atom 2) k (List.mem_cons_self ..)).1
  simp [Control.left] at h

example : ¬ ProperSubtree.accepts (policy [Control.left,.atom 1]) Diagonal.full := by
  intro k
  have h := (children (a := .atom 1) (b := .atom 2) k (List.mem_cons_self ..)).2
  simp [Control.left] at h

example {D c r} : Algebra.Law D c r ↔
    Conv (.app (Algebra.foldAt r) (.app (Algebra.under c) (.var 0)))
      (.app (.app (.app (.inst (.var 1) (D.liftAt 0)) (.inst ident (D.liftAt 0)))
        (Algebra.foldAt r)) (.var 0)) := Iff.rfl

open F17.ProperSubtree.Selector (left right options counterexample)
open F17.Tags (absD constFin closedAbs bot cb)

example :
    let f := absD (fun _ => left)
    let g := absD (fun _ => right)
    let A := (Q Control.J Control.left).holds
    Pure.Model.Closed f ∧ Pure.Model.Closed g ∧
    A f ∧ A g ∧ ¬ A (Square.joinD f g) := by
  have d : free Control.J Diagonal.vv := by
    rw [Control.exactTags]
    simp [free,Control.sample,Control.left,Control.right,Boundary.endo,ty,sel,
      FiniteSelectors.spine,Diagonal.vv]
  obtain ⟨c,e,l,r,h⟩ := counterexample (W := policy Control.J) (SelectorArrows.outside d options)
  refine ⟨closedAbs (constFin _) (fun _ _ => c),closedAbs (constFin _) (fun _ _ => e),?_,?_,?_⟩
  · apply (original _ _ _).mpr
    intro x u _
    rw [Tags.eval (constFin _) u]
    exact l
  · apply (original _ _ _).mpr
    intro x u _
    rw [Tags.eval (constFin _) u]
    exact r
  intro y
  apply h
  have z := (original _ _ _).mp y bot cb (Diagonal.basic _ _ _)
  rw [Square.combine,Tags.eval (constFin _) cb,Tags.eval (constFin _) cb] at z
  exact z
```

## Statement and axiom readback

Each of the following 101 names has prefix `F17.SelectorArrows.`. The table reports the actual results of `#print axioms` for every named theorem. The 16 examples above are additional checks. No declaration used `sorryAx` or any axiom outside the three listed. The source scan found no proof placeholders or native decision procedures.

To repeat the statement and axiom checks from the repository root, run the following after the scoped build.

```sh
python3.12 - <<'PY' | (cd formal && LEAN_NUM_THREADS=1 lake env lean --stdin)
from pathlib import Path
import re
print("import FrontierResearch.SelectorArrows.Control")
names = []
for source in sorted(Path("formal/FrontierResearch/SelectorArrows").glob("*.lean")):
    text = source.read_text()
    scope = re.search(r"^namespace (\S+)", text, re.M).group(1)
    for short in re.findall(r"^theorem (\w+)", text, re.M):
        names.append(scope + "." + short)
assert len(names) == len(set(names)) == 101
for name in names:
    print("#check", name)
    print("#print axioms", name)
PY
```

| Exact axioms | Declarations |
| --- | --- |
| propext | `absent`, `Boundary.nonzero`, `Carrier.distinct`, `Control.exactTags`, `own`, `available` |
| propext | `injective`, `arity_spine`, `parse_ty`, `parse_eq` |
| propext, Classical.choice, Quot.sound | `notHigh`, `children`, `necessary`, `admission`, `guardedAdmission`, `Boundary.cross` |
| propext, Classical.choice, Quot.sound | `Boundary.staleFailure`, `preserved`, `improved`, `coupled`, `stableU`, `inside` |
| propext, Classical.choice, Quot.sound | `Carrier.exclusion`, `Control.siteAt`, `Control.checkedSite`, `Control.activated`, `Control.branches`, `Control.changed` |
| propext, Classical.choice, Quot.sound | `Control.compareTags`, `Control.missing`, `Control.outside`, `Control.newCase`, `original`, `guarded` |
| propext, Classical.choice, Quot.sound | `recoveryBoth`, `repair`, `ready`, `policies`, `noRule`, `Programs.codeHas` |
| propext, Classical.choice, Quot.sound | `Programs.codeActs`, `Programs.inhabited`, `Programs.excluded`, `noGround`, `low`, `approximation` |
| propext, Classical.choice, Quot.sound | `coincide`, `fixedPoint`, `fresh` |
| propext, Quot.sound | `twoHoles`, `Boundary.identPasses`, `Boundary.continuous`, `Boundary.closedPulse`, `Boundary.onPulse`, `Boundary.offPulse` |
| propext, Quot.sound | `Boundary.test`, `Carrier.okArg`, `Carrier.valid`, `Carrier.safeM`, `Carrier.descendants`, `Carrier.signs` |
| propext, Quot.sound | `Carrier.covered`, `Carrier.active`, `Carrier.outside`, `Control.legalTags`, `Control.site`, `Control.extendsPrevious` |
| propext, Quot.sound | `Control.limitCase`, `Programs.seedHas`, `Programs.readHas`, `ground`, `nextCut`, `increasing` |
| propext, Quot.sound | `recover`, `recoverLimit`, `finiteList`, `finMix`, `closedMix`, `growsMix` |
| propext, Quot.sound | `atComponent`, `atFree`, `finCut`, `finTag`, `closedCut`, `smaller` |
| propext, Quot.sound | `atArrow`, `atSlot`, `elsewhere`, `shape`, `strict`, `coverTest` |
| propext, Quot.sound | `memTags`, `rootFree`, `listed` |
| none | `same`, `variance`, `lower`, `upper`, `bounds`, `outside` |
| none | `belowMix` |

## Source hashes

| Module | SHA-256 |
| --- | --- |
| [Admission](../../formal/FrontierResearch/SelectorArrows/Admission.lean) | `a01af09b6d0dfba3d359710cc9b0f2c1835b4ac95fbfb3696de5f403c79853bc` |
| [Boundary](../../formal/FrontierResearch/SelectorArrows/Boundary.lean) | `9ae6156fb67bfab5145414be6055c5111a96ea308d9201e56d81df8fa3eee3c7` |
| [Bounds](../../formal/FrontierResearch/SelectorArrows/Bounds.lean) | `1f94dbafb83a4f9dc46838c1f98d482a63bfc620fa74189cc5853ad15a91cb8a` |
| [Carrier](../../formal/FrontierResearch/SelectorArrows/Carrier.lean) | `0d126d8493aadef5509fd8b403beb2cfb1099358c67ee5a6be6b72763d7d168b` |
| [Control](../../formal/FrontierResearch/SelectorArrows/Control.lean) | `8530c89536f3f71b3ea8d03715c80b00cdafce54c72b9645aee4bbafee7f582b` |
| [Law](../../formal/FrontierResearch/SelectorArrows/Law.lean) | `e90648088ee76b803d59bdc9c1568dc4e00fd6fa0591445d968b670a00f3f530` |
| [Programs](../../formal/FrontierResearch/SelectorArrows/Programs.lean) | `31fdf35c07e550d9287a558e4d90726f397f4738fc217af7b7886240df083e9a` |
| [Recovery](../../formal/FrontierResearch/SelectorArrows/Recovery.lean) | `9e57ec05316746f1c7b5a5305682d3305e3289c57ee0914e4b17ac1b80dd7dd6` |
| [Tags](../../formal/FrontierResearch/SelectorArrows/Tags.lean) | `0385761f6988e0bd3f71ed020b339c3a56c4ea9ce505150436ad2f2637811b11` |
| [Tree](../../formal/FrontierResearch/SelectorArrows/Tree.lean) | `0a202a1d002b6b4bd626a69cdc45d378a95e59e69f949788ebf2ecf31b26aa19` |
