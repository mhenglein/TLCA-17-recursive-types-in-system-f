# TLCA 17 · direct stack argument

**Historical checkpoint, 15 December 2026.** For the reviewed result on main, use the [paper](../../output/pdf/word-transfer.pdf), [editable LaTeX](../../paper/word-transfer.tex), [standalone proof](../../proof/README.md) and [integration record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7750487741). The [policy change](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107#issuecomment-7749023409) removed the Lean and publication freeze. The commands below reproduce the earlier stages.

[Descent](cert/Descent.md) now proves `noRetraction` and `noLaw` for every closed System F type S and all closed maps of the displayed types. For Z(S) = ∀A.(S→A)→A there is no open βη left inverse to an encoding into S. The argument uses witnessed lengths. It does not require the unproved `TraceChains` in [the earlier conditional proof](cert/Bridge.md). [Boundary](cert/Boundary.md) checks the signature and controls. See [the argument](../../notes/trace-replay-117.md), [earlier review](Review.md), [parity sketch](../../notes/global-parity.md) and [problem](../../research/problem.md).

The [current statement](../../research/claims/C154.md) concerns definitions preserving the underlying System F fragment. For the strictly positive reader P, [the open retraction exists](../../research/claims/C048.md). A full recursor at P on an arbitrary carrier remains open. [Parameter](cert/Parameter.md) and [Shared](cert/Shared.md) test a shared extra assumption z : ∀X.X. See [the scope and evidence](../../notes/trace-replay-117.md#scope-of-the-source-rule). See the [review record](../../notes/trace-replay-117.md#evidence-and-open-review) for scope and remaining checks. The [completed review](../../reviews/word-transfer.md) records the later checks.

**[Earlier proof outline](../../notes/trace-replay-117.md#the-direct-argument).** The supplied [seven-page review PDF](paper/TLCA17.pdf) and [editable LaTeX input](paper/TLCA17.md) are a snapshot, with the original review label and credit. That historical paper only describes the conditional approach. The fenced sources preserve the exact bytes used for the original checks. Run `bash experiments/trace-replay-117/check.sh --unpack` from the repository root to recover the original `.tex` and `.lean` files in a fresh directory.

## Check the direct proof alone

Start with the [portable test](standalone/README.md), [necessary specifications](standalone/Target.md) and [direct construction from Recorded](standalone/AllPasses.md). The [finite-context extension](standalone/OpenTarget.md) allows arbitrary extra parameters and [Compounds](standalone/Compounds.md) tests a reader objection. The test uses just these local sources, Python 3.12 and Lean 4.33.1. It omits the earlier conditional argument and the full research library.

```sh
python3.12 -B experiments/trace-replay-117/standalone/assemble.py
```

## Reproduce the checkpoint

Use a clone with [base 8d16281293f59523da3f0012b9b4bb73c59ddb6a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8d16281293f59523da3f0012b9b4bb73c59ddb6a), Git, tar, Bash, Python 3.12 and Lean 4.33.1 with Lake and leanchecker. If using a shallow clone, fetch the base commit too. From the repository root run

```sh
bash experiments/trace-replay-117/check.sh
```

The checker creates a fresh temporary directory, extracts the pinned sources from Git, reconstructs the inputs, and checks [SHA-256 hashes](inputs.sha256) from the handoff before execution. It prints the directory for inspection. The restored editable file is `paper/TLCA17.tex` there. It uses only standard LaTeX packages and embeds the bibliography. The preserved PDF is supplied, not rebuilt by the checker. The script runs the original [command sequence](replay-package.sh) with one Lean thread, including fresh kernel replay of Audit. Check `Audit.out` for the actual hypotheses and dependencies. The summary in `logs/audit.log` has only the last four lines per module. The next step builds `FrontierResearch.Erase`, checks the support, numbered traversal and parity inputs, and replays `BranchAudit` in a fresh kernel. Use `--unpack` to stop after checking hashes. Logs and compiled files stay outside this repository. No GitHub token is needed.

## Dependency boundary

- [Source](cert/Source.md) derives an open left inverse for Z(S) = ∀A.(S→A)→A from the full recursion equation. This body is positive by two domain crossings. It does not decide the strictly positive fragment.
- [Traversal](cert/Traversal.md) and [Observation](cert/Observation.md) take two closed typings and raw open conversion to FirstPass.Recorded. [Exact](evidence/Exact.md) retains the separate input with SHA-256 `ceee753d06de3eaac6bf6047c54c85dd14fa3ba6d0b6f5cafcef37231fdd75fc`.
- [Closure](cert/Closure.md) treats colours on saved environments. [Gate](cert/Gate.md), [Replay](cert/Replay.md) and [Origin](cert/Origin.md) supply separate local tests. They do not connect the two executions by themselves.
- [Chains](cert/Chains.md) and [Suffix](cert/Suffix.md) prove strict growth and comparison **given** witnesses. [Bridge](cert/Bridge.md) combines the conditional result. [Audit](cert/Audit.md) exposes theorem statements and axioms. [Compare](cert/Compare.md) checks a finite sample independently of the proof.

## Support for the one-chain question

[SupportSplit](cert/SupportSplit.md) adapts [R2Split](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744703124) and [R2Neutral](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742525252). The support handoff reports SHA-256 `efd00f972443171ac0cbcef81cc649d02113b9a31d489284423fb38a6d1fa66c` for the earlier full input. Here the substitution extracts use `F17.CutSub` and the namespaces in Observation to avoid collisions. [Tied](cert/Tied.md) is the new synchronization proof supplied with that adaptation. It uses ordinary stack projection. See the [resumption note](../../notes/trace-replay-117.md) for the limit. All 19 original handoff inputs retain their hashes.

## Numbered traversal

[Numbered](cert/Numbered.md) lifts each actual recorded pass. [NumberedTree](cert/NumberedTree.md) connects these passes to the typed open equation using the support proof. See `Cut17.Numbered.fromRaw` and `Cut17.Numbered.Needed`. The latter is a proposition, with no proof. The local controls include the identity retraction on every closed type and selection between equal references with distinct labels.

## Direct stack parity

[Sides](cert/Sides.md) keeps reception bits on the actual pending casts. `onePass` and `nextPass` give two equations for a whole-prefix colouring satisfying `Since`. The [test audit](cert/BranchAudit.md) checks statements and dependencies. [Choose](cert/Choose.md) adapts [R2Split.select](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744883418) to the support names. [CheckTree](cert/CheckTree.md) is the supplied compatibility test for [4c3ac75](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4c3ac757e4304b1c7bbaac51e7d38a501d714c2b). See [17-RETURN-R2's final handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7745089569). These two tests identify a reference after merging names. No inference equating a decoration label to a syntax leaf is used.

## Historical colours

[Forest](cert/Forest.md) records exactly the gates created by written arrows. [AllPasses](cert/AllPasses.md) supplies a fixed tree and the whole-prefix comparison at each pass. `allPasses` needs only the closed target, the two typings and the raw open retraction. `propagate` also extends a consistent suffix assignment, but a separate argument is required for terminal slots omitted by that suffix.

## Suffix comparison

[Shadow](cert/Shadow.md) gives a second typing on the same execution. [Ages](cert/Ages.md) discharges its timing premise for every previous pass boundary. [Odd](cert/Odd.md) combines these comparisons and the full-prefix tree with the all-one test for base oddness. The current entry point is `Cut17.Numbered.Shadow.fromEquation`. See the [positive and negative controls](cert/SuffixTests.md) and [scope of the result](../../notes/trace-replay-117.md#omitted-choices-and-the-all-one-test). The next section connects this result to strict growth of witnessed lengths.

## Choice paths and components

[Routes](cert/Routes.md) extracts the actual transfers of each binder. [Components](cert/Components.md) proves that no two old components merge, an earliest choice reaches every member, and refinement in a later pass gives strict progress in demand order. [TwoDemands](cert/TwoDemands.md) tests the latter statement on a typed gate crossing. [Written](cert/Written.md) gives a finite maximum for paths made of witnessed lengths and reduces the obstruction to RouteGoal. [Endpoint](cert/Endpoint.md) synchronizes the comparisons at the free slots. [Projection](cert/Projection.md) projects a strict step to a longer written path. [Region](cert/Region.md) locates each fresh positive root under a child of the preceding group. [Node](cert/Node.md) tracks opposite colours at an inherited slot. [Length](cert/Length.md) gives a strict gain for a root older than the current pass. [Paint](cert/Paint.md) chooses an odd root below the parent or the same earlier parent. [Descent](cert/Descent.md) uses a strict improvement at the first repeated letter to absorb every remaining suffix. See `transferWord`, `routeGoal`, `noRetraction` and `noLaw`. The final audit prints the actual hypotheses and checks the exact axiom lists.

## Provenance

The [source implication](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741467016), [typed traversal](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7743072074), [gate](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741029259), [replay](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741954055) and [token observation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744191455) come from the linked project work. The supplied review integrates those inputs and adds the remaining tests and repairs. Review.md changes only a local link for the fenced format. The pinned base supplies the existing [license](../../LICENSE), [Mendler source notes](../../sources/mendler.md) and [ICFP comparison](../../sources/icfp99.md).
