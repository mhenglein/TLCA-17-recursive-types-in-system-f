# Verification of the reader exclusion

13 December 2026 · [issue 61](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/61) · [ordinary argument and scope](../../notes/selector-reader.md)

| Revision | SHA |
|---|---|
| Verified main at claim | `a3704a0b69d6427080c7dc19da27f867f9526294` |
| Released #59 dependency, including #57 | `469e9c96964d6fbf06ccbc97c89615692f95fcf6` |
| Model and exclusion | `1c76a77204ecdb22d15f4ba11ced00712d409c7a` |
| 19 Lean modules and initial controls | `fca7e5e461cb67156db4ee49902ac2c978c6bf90` |
| Guarded and joint controls | `495d7859c4b836f4117b264c6c6373c50c9e4fc7` |
| Final test including target transfer | `83dcefa74073abfd1ec96515b51b42a2ab0a2442` |
| #62 external test input | `06a0c594e79279835f78377ca7c423e0c83d6181` |

The branch `codex/tlca-17-selector-reader` advanced to the #59 tip before the scoped commits. There are no changes to those dependencies. The [scoped root](../../formal/FrontierResearch/SelectorReader/Control.lean) imports the new proof and internal tests. Shared imports and audit inventory remain with the lead. The separate #62 test imports six additional modules from a pinned revision in scratch space.

## Checked results

* **PASS** under Lean 4.33.1 with one worker and a private worktree build. Lake reported 233 build jobs including dependencies. Fresh kernel replay of `FrontierResearch.SelectorReader.Control` and its imports passed.
* **PASS** for the 170 theorem types and `#print axioms` results in all 19 new modules. No placeholders, custom axioms or native decision procedures. The exclusion and the combined inhabited case use only `propext`, `Classical.choice` and `Quot.sound`. The table below gives the exact sets. The audit also printed the surrounding definitions and checked the imported theorem signatures.
* **PASS** for 17 additional checks below. The last check writes out the recursor type and both sides of the open equation. The free result type has index 0. The free term indices 1 and 0 are the step and input. `Algebra.foldAt r` applies the lifted r to that result type and step. The identity is instantiated at the lifted carrier. `Has.inst` retains an arbitrary well-scoped argument. `Conv` includes both β rules and both η rules.
* **PASS** for the separate [#62 input test](../../experiments/selector-reader/Reader62.lean). All eleven declarations compiled. Direct `leanchecker Reader62` passed using the compiled imports. All eleven use only the three axioms above. `boolOutside` uses only `propext`. The #62 modules are absent from the scoped root. No #62 code was edited.
* **PASS** for the shared root via `bash formal/check.sh`, including its existing 223-declaration axiom inventory, kernel check and fresh root replay. This inventory does not list the scoped theorem.
* **PASS** for `python3.12 scripts/check.py --experiments` under Python 3.12.5. All 35 tests passed. E001 matched 43 fixtures. E002 matched 84 fixtures. These are regression checks. They do not certify the Lean results.

No bounded search contributes to the exclusion. The closed terms, signs, failure of the old grammar, actual instance admissions, guarded recovery and open projections all have Lean proofs. A finite failure or interruption would count as UNKNOWN. No external review, publication or merge is claimed.

## Recheck in a separate checkout

Use the source revision above or its documentation-only successor, a separate build directory and no concurrent Lean invocation. With the documentation present, run from the repository root.

```sh
export LEAN_NUM_THREADS=1
(cd formal && lake build +FrontierResearch.SelectorReader.Control)
(cd formal && lake env leanchecker --fresh FrontierResearch.SelectorReader.Control)
bash formal/check.sh
python3.12 scripts/check.py --experiments
```

The final clean-clone check runs `python3.12 scripts/reproduce.py --output <fresh-directory>` outside the tree for its outputs. Its default gate omits Lean. The Lean commands above are separate.

### Controls and target consequence using issue 62

The three original modules (Check, Reader and Separation) were byte-identical at `202f630ccd23d90bad70c5cc34a4f724388ec625` and `1a6ffa9a2140003fddf0d4f343b21278bdfa98a2`. The latter added Joint. All four input files also match the #62 handoff `6a2ee43508b8efb9034c9812212174e270dfe8fb` byte for byte. The final run pins all six input modules at `06a0c594e79279835f78377ca7c423e0c83d6181`, adding Relative and AtTarget. The scoped control imports the existing proofs of the two weaker laws at Joint.N and its failure of safety. It makes no use of the fixed-constructor argument or Descent. The commands require the commit to be present locally.

```sh
set -e
export LEAN_NUM_THREADS=1
reader=06a0c594e79279835f78377ca7c423e0c83d6181
readerTmp=$(mktemp -d)
git archive "$reader" formal/FrontierResearch/FiniteSpecialisation | tar -x -C "$readerTmp"
(
  cd formal
  export LEAN_PATH="$readerTmp/formal:$PWD/.lake/build/lib/lean"
  for moduleDir in "$PWD"/.lake/build/lib/lean/FrontierResearch/*; do
    target="$readerTmp/formal/FrontierResearch/${moduleDir##*/}"
    [ -e "$target" ] || ln -s "$moduleDir" "$target"
  done
  for stem in Check Reader Separation Joint Relative AtTarget; do
    leanSrc="$readerTmp/formal/FrontierResearch/FiniteSpecialisation/$stem"
    lean -j1 -R "$readerTmp/formal" -o "$leanSrc.olean" "$leanSrc.lean"
  done
  lean -j1 -R ../experiments/selector-reader -o "$readerTmp/formal/Reader62.olean" \
    ../experiments/selector-reader/Reader62.lean
  "$(lean --print-prefix)"/bin/leanchecker Reader62
)
```

| Input at #62 | SHA-256 |
|---|---|
| Check | `bddf10679a4fb4196bb25e0ebde5f81af65fd4ed1ae9b34e10adec972b126f3c` |
| Reader | `813c95f3421da485f9c3a3b494345bcb1c41a08537cbe099ce3a77f3fe90df1b` |
| Separation | `4071aa28b30983ef3e14f0aeb888cacf72ca7134855866815e04f9bcb754698a` |
| Joint | `4a3e4e747bd20a2784bcae4c88b4cea88531e68dadf6dfcb0213f2b43cdb54e3` |
| Relative | `80609fbfc6905398c17ad2a543a724242cfb69a8ea534588e5084295f8375fa4` |
| AtTarget | `e5cd0bc4bf6b72a10438e7a8ab9a8966f45f37584766bfb07003aac16e36d2a1` |

### Statement and axiom readback

These commands generate one file in a private temporary directory from the 19 modules and the Lean block below.

```sh
scratch=$(mktemp -d)
export scratch
python3.12 - <<'PY'
from pathlib import Path
import os, re
root = Path(os.environ['scratch'])
doc = Path('results/selector-reader/verification.md').read_text()
spec = doc.split(chr(96)*3 + 'lean\n')[1].split(chr(96)*3)[0]
names = []
for p in sorted(Path('formal/FrontierResearch/SelectorReader').glob('*.lean')):
    src = p.read_text()
    ns = re.search(r'^namespace (\S+)', src, re.M)[1]
    names += [ns+'.'+n for n in re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)', src, re.M)]
assert len(names) == len(set(names)) == 170
lines=[spec.splitlines()[0]]
for n in names:
    lines.extend(['#check '+n,'#print axioms '+n])
for n in 'key code challenge tag val Legal Clean Visible below Good principal small holds agrees accepts interp scope Bridge B ty Free Complete largest Input F Bounds L U cut Q policy trap after answer seen grow fire invoke Carrier.arg Carrier.M Programs.seed Programs.codeM Programs.readM Pairing.pair Pairing.get Pairing.proj Control.τ Control.σ Control.splitB Control.hole Control.SiteAt'.split():
    lines.append('#print F17.SelectorReader.'+n)
for n in 'F17.I F17.P F17.FiniteSelectors.Carrier.body F17.FiniteSelectors.Carrier.handler F17.FiniteSelectors.Carrier.payload F17.MixedSelectors.wrap F17.SelectorUnions.limit F17.Diagonal.fill F17.Scott.G F17.Scott.body F17.Scott.recTy F17.Scott.inZero F17.Diagonal.check F17.Diagonal.safe F17.Instances.sign F17.ProperSubtree.covers F17.Interaction.recursion F17.Algebra.Law F17.Algebra.foldAt F17.Algebra.under F17.ident F17.Has F17.Conv'.split():
    lines.append('#print '+n)
for n in 'F17.SelectorArrows.noRule F17.SelectorArrows.parse_eq F17.Diagonal.literal F17.MixedSelectors.wrapGrows'.split():
    lines.append('#check '+n)
(root/'Readback.lean').write_text('\n'.join(lines)+'\n'+'\n'.join(spec.splitlines()[1:])+'\n')
PY
(cd formal && lake env lean "$scratch/Readback.lean")
```

### Additional exact statements

```lean
import FrontierResearch.SelectorReader.Control
open F17 F17.SelectorReader F17.SelectorReader.Carrier

example : I = .all (.arr (.var 0) (.var 0)) := rfl
example : B = .all (.arr (.arr I (.var 0)) (.var 0)) := rfl
example (p t) : scope p t ↔ t = I ∨ t = B := by
  constructor
  · rintro ⟨(_|_),e⟩
    · exact .inl e
    exact .inr e
  rintro (e|e)
  · exact ⟨.one,e⟩
  exact ⟨.read,e⟩
example : M = .all (.arr (.arr (P (.arr (.arr B (.var 0)) (.arr B (.var 0))))
    (.var 0)) (.var 0)) := rfl
example (s) : ProperSubtree.covers s true M ↔
    (s true B ∧ s true I) ∧ s false B ∧ s false I := signs s
example : Ty.ok 0 M ∧ Diagonal.check true M ∧ ProperSubtree.covers scope true M :=
  ⟨okM,safeM,covered⟩
example : SelectorArrows.parse B = none := rfl
example : ¬ ProperSubtree.covers SelectorArrows.members true M := Carrier.outside.2.2.1
example : ¬ Diagonal.check true (.arr (.all (.arr (.arr (.var 0) (.var 0))
    (.var 0))) I) := by
  simp [Diagonal.check,Diagonal.safe,Instances.sign]
example : Has 0 [] Control.returnI B ∧ ¬ policy B small :=
  ⟨Control.returnHas,Control.pinned.2⟩
example : Has 0 [] Programs.seed M ∧ Has 0 [] Programs.codeM (.arr (Scott.G M) M) ∧
    Has 0 [] Programs.readM (Interaction.recursion M (Scott.G (.var 0))) :=
  Programs.inhabited
example (k : Keys M) : Control.SiteAt policy ∧
    Control.SiteAt (after k (start k.a Programs.codeM)) := Control.activated k
example (k : Keys M) (w) {f} (c : Pure.Model.Closed f) :
    (holds policy B initial f ↔ holds (after k w) B initial f) ∧
    (holds policy B initial f → SelectorUnions.Increasing (fun m => cut m f) ∧
      SelectorUnions.limit (fun m => cut m f) = f ∧ ∀ m,
        holds policy B initial (cut m f) ∧ holds (after k w) B initial (cut m f)) :=
  recoveryBoth k freeM w .read c
example {f x t} {q : Tags.Can} (v : L .read f) (o : Ty.ok 0 t) (d : Free t)
    (c : Pure.Model.Closed x) (h : Clean x) (g : Good q.holds)
    (a : ∀ y, Pure.Model.Closed y → L .one y → q.holds (Tags.ap x y)) :
    below (act f t x) (Tags.ap x (largest (L .one))) := by
  have e := a _ (closedLargest _) (bounds.complete .one).top
  exact ((fixedPoint _ _).mp v).1 t o d _
    (principalGood (g.cap (Tags.closedAp c _) e)) x c h
    (fun _ u b => below.ofSub ((Height.sub.refl _).app (includes u b)))
example {c r} (p : Has 0 [] c (.arr (Scott.G M) M))
    (v : Has 0 [] r (Scott.recTy M)) : ¬ Algebra.Law M c r := Programs.excluded p v
example : ¬ Algebra.Law M Programs.codeM Programs.readM :=
  Programs.excluded Programs.codeHas Programs.readHas
example {n c r a f} (o : Ty.ok 0 n) (g : Diagonal.check true n)
    (z : ProperSubtree.covers scope true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (.all (.arr (.all (.arr (.arr (.var 0) ((n.liftAt 0).liftAt 0))
      (.arr (.arr (.var 0) (.var 1)) (.arr f (.var 1)))))
      (.arr (n.liftAt 0) (.var 0))))) :
    ¬ Conv (.app (Algebra.foldAt r) (.app (Algebra.under c) (.var 0)))
      (.app (.app (.app (.inst (.var 1) (n.liftAt 0)) (.inst ident (n.liftAt 0)))
        (Algebra.foldAt r)) (.var 0)) :=
  noRule (f := f) o g z p v
```

## Axiom inventory

Names below are relative to `F17.SelectorReader`. Multiple rows with the same axiom list form one group. Each named theorem appears once.

| Exact axioms | Declarations |
|---|---|
| none | `seenMono`, `either`, `Complete.base`, `Complete.down`, `closedLargest`, `Complete.top`, `includes`, `same` |
| none | `inputMono`, `variance`, `support`, `refineInput`, `lower`, `upper`, `bounds`, `Carrier.freeM` |
| none | `outside`, `admitted`, `valid`, `tagLegal`, `bottomLegal`, `below.refl`, `below.trans`, `below.ofSub` |
| none | `below.app`, `Good.legal` |
| propext, Quot.sound | `goodAnswer`, `finBranch`, `growClosed`, `finGrow`, `cleanGrow`, `seenZero`, `seenNext`, `builds` |
| propext, Quot.sound | `noFix`, `shape`, `preserved`, `improved`, `coupled`, `stableU`, `inside`, `Carrier.okArg` |
| propext, Quot.sound | `Carrier.okM`, `packed`, `okRead`, `finRead`, `finTag`, `Control.legalTags`, `Control.site`, `Control.returnHas` |
| propext, Quot.sound | `Control.notSmall`, `finite`, `closedCut`, `smaller`, `ground`, `nextCut`, `increasing`, `recover` |
| propext, Quot.sound | `recoverLimit`, `cleanCut`, `cutAp`, `cutAct`, `atBottom`, `zeroCut`, `extraGood`, `basic` |
| propext, Quot.sound | `goodHolds`, `goodInitial`, `finOut`, `outer`, `middle`, `inner`, `probeClosed`, `run` |
| propext, Quot.sound | `success`, `silent`, `Programs.seedHas`, `Programs.readHas`, `inputCut`, `freeCut`, `finVal`, `closedVal` |
| propext, Quot.sound | `skip`, `raised`, `upMatch`, `rejectTrap`, `afterSound`, `closedRaw`, `low`, `legalLow` |
| propext, Quot.sound | `supply`, `tickSupplies`, `keyVisible`, `below.clean`, `tickSmall`, `principalGood`, `smallGood` |
| propext, Classical.choice, Quot.sound | `spare`, `Carrier.outside`, `Carrier.exclusion`, `Control.siteAt`, `Control.activated`, `Control.pinned`, `Control.newCase`, `cleanU` |
| propext, Classical.choice, Quot.sound | `goodL`, `oneCut`, `vary`, `meet`, `move`, `guarded`, `recoveryBoth`, `complete` |
| propext, Classical.choice, Quot.sound | `policies`, `equation`, `accessible`, `noRule`, `own`, `soundPolicy`, `meaning`, `original` |
| propext, Classical.choice, Quot.sound | `repair`, `before`, `Pairing.unpack`, `Pairing.openPair`, `Pairing.model`, `weaken`, `substitute`, `fixed` |
| propext, Classical.choice, Quot.sound | `Programs.codeHas`, `Programs.codeActs`, `Programs.inhabited`, `Programs.excluded`, `approximation`, `coincide`, `fixedPoint`, `tagUp` |
| propext, Classical.choice, Quot.sound | `tagPut`, `upTm`, `upTy`, `subTm`, `subTy`, `sound`, `sameCut`, `subMatch` |
| propext, Classical.choice, Quot.sound | `keys`, `instantiate`, `typing`, `typed`, `compareFill`, `patternPasses` |
| propext | `Carrier.safeM`, `Carrier.signs`, `Carrier.covered`, `apart`, `hit`, `filled`, `lookup`, `closedTag` |
| propext | `parts`, `exposed`, `noHighTrap`, `cleanTrap`, `noCommon`, `separate`, `unique`, `fails` |
| propext | `codeLow` |
| propext, Classical.choice | `Pairing.typed` |
| Quot.sound | `envEq` |

## Source hashes

SHA-256 at `83dcefa74073abfd1ec96515b51b42a2ab0a2442`. The 19 modules match `fca7e5e461cb67156db4ee49902ac2c978c6bf90`. Module names under `formal/FrontierResearch/SelectorReader/` omit the extension.

| Source | SHA-256 |
|---|---|
| `Answer` | `6841a40fc45118acdba4942d4abf935e576caea2b252020c58f57573e14efc4b` |
| `Bounds` | `545be3ea5e14de739628a8be928ac3958c78948e257c55f563f65476743e8c97` |
| `Carrier` | `8cf4c740f4a1d01460a37e7e99ff9524a660ece0ef1b03c93bff11654276305c` |
| `Code` | `825754eef67b84ea47cd6c33bda0e77df8ecb98ca2f4479ef9d934e66f1e619d` |
| `Control` | `c476ad8de11ede126383272f9bc0586a60c384f64f3fe6feed41dbeb92f5d32b` |
| `Cuts` | `543c47a887e95a1a88f2e9a8810345fdf3d662394eb28f1c3e2484ed30bdf4e6` |
| `Guard` | `6acfae5ea30853f0f9c93561badce17cf17ef6e6d04e85314c2e126abc1dfd99` |
| `Law` | `24b47601bbea15bc25a6d801d111b4d0efcc22165f5c7758b83b59ca9126b00d` |
| `Literals` | `e55a9ae90917d2545fecce32c2d076fad3ed086b3fa9aca6fc5208c24a5f13d2` |
| `Pairing` | `23e18f80b88da487a859be3c151fe0ace82a57b93ec367f2818ff9fd63a234ce` |
| `Policy` | `a97b66ade3e4f47593d856068fa0d722c323eb2ceefd2bbb96a1e2580ded7d69` |
| `Probe` | `f7023faae84045b516a213fa11feacbc9e4d45737fc777dc9b31110e15352c9b` |
| `Programs` | `3b820700795ec0f34e60843db3781ff567da88ab4b5d08d6fc418d0ca4fae038` |
| `Recovery` | `d973dfcc74308b836c1d2177b52edec3db17781495a30a67f49483e0cb7c360f` |
| `Sound` | `06fc38965df1f19bc0a3a9c9fd2011519ed4fbab318a6d67c0d90f55c0db84f8` |
| `Sub` | `a3c704001459c2c197f07be51ae9d319d543a280ab2b0a5d8c818a32ff650eac` |
| `Traps` | `2c516b180f17306dd3a25fc7a7719e4c7f5b135b6b8d85cb0503ccfcdb396e62` |
| `Typing` | `ce933b66a82590cb165b5f6c32552b467608b7a745c5089195c5f5bdb4597b40` |
| `Visible` | `5da43e0c03b7ff0a69c20ba1f287887c404153f9ddf7cefe0d2582e0c8ba37af` |
| `experiments/selector-reader/Reader62.lean` | `d3137263e6148d6891b7ef0f73238b3c10e23108ef050f83414eae6e5765ea57` |
