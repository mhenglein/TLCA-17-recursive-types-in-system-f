# TLCA 17 · Check the direct proof with plain Lean

**Historical export for [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117).** The [closed entry points](Target.md) are `TLCA17.noRecursor` and `TLCA17.noUnfold`. They rule out supplying the respective open rules at every positive System F body. Both specialize to Z(X) = ∀A.(X→A)→A. [OpenTarget](OpenTarget.md) proves the stronger results `TLCA17.Open.noRecursor` and `TLCA17.Open.noUnfold` allowing arbitrary common parameters. The [source rule](../../../sources/mendler.md) allows two domain crossings. See the [mathematical argument](../../../notes/direct-word-proof.md) and [scope](../../../notes/trace-replay-117.md#scope-of-the-source-rule). The [current standalone proof](../../../proof/README.md) is already extracted on main. For the reviewed version see the [paper](../../../output/pdf/word-transfer.pdf), [source](../../../paper/word-transfer.tex) and [checks](../../../results/word-transfer.md). The older [conditional paper](../paper/TLCA17.pdf) does not contain this direct proof.

## Run

From the repository root, with Python 3.12 and Lean 4.33.1 including `leanchecker`, run

```sh
python3.12 -B experiments/trace-replay-117/standalone/assemble.py
```

This works from an extracted source tree without Git. It prints the standalone source directory, then checks it with one Lean thread. The checker writes compiled files and logs in a second fresh temporary directory. To export without compiling, append `--extract`. Move the printed source directory to another machine and follow [CHECK.md](CHECK.md). No project checkout or Lake dependencies are needed there.

## What to inspect

1. [System F](../../../formal/FrontierResearch/SystemF.lean) has separate indices for type and term variables. The [recursor type](../../../formal/FrontierResearch/Interaction/Live.lean#L9-L13) and [open equation](../../../formal/FrontierResearch/Algebra/Law.lean#L10-L20) are the project's exact definitions. [Target](Target.md) counts arrow domains of each free occurrence of X, substitutes S for X in the constructor and keeps X at index zero under the result binder in the step. One positive body without nested fixed points is enough to refute a definition that must cover all of them.
2. [Source](../cert/Source.md) specializes the result to Z(S). The step ignores the recursive call. The proof uses both η rules on an open variable. The argument from [Observation](../cert/Observation.md) to [Traversal](../cert/Traversal.md) proves a necessary head observation from raw βη conversion. A finite bound on the number of head steps is never assumed.
3. [AllPasses](AllPasses.md) takes `FirstPass.Recorded` directly. At a node `liftRun` decorates the given execution and produces one terminal deck. For a demanded child `atK` selects an argument on that very stack, `choose` takes its decoration and the induction applies to the recorded child. Child types are strictly smaller. Birth numbers identify gates along one history. Siblings may reuse numbers. The proof descends one child at a time and never compares numbers in different continuations.
4. [Odd](../cert/Odd.md) gets both parity tests on that run. [Written](../cert/Written.md) uses lengths witnessed by paths. [Descent](../cert/Descent.md) transfers a word through the chosen branch. The longer word in Z(S) contradicts maximality in S. The [shared parameter extension](../cert/Shared.md) is separate.
5. [Boundary](../cert/Boundary.md) includes typable candidates which fail the equations, the identity control and an open inverse in the opposite direction. [Target](Target.md) rejects a single domain crossing and an out-of-scope variable. A strictly positive reader passes its syntax test. Its [open retraction exists](../../../research/claims/C048.md). The full recursion equation on an arbitrary carrier for that reader remains a different question.
6. [Printed](Printed.md) gives `TLCA17.transfer` with no tree premise, `TLCA17.noMendler` with the computation written out and `TLCA17.Example.direction` for the two inhabited types in §2. It also proves that [1] is the only nonempty word at the polymorphic identity and exhibits the separate length-two path.

## Two extra checks

- For every well-formed finite ambient context, [RuleTyping](RuleTyping.md) checks the two sides, [Flexible](Flexible.md) derives a left inverse, [Renaming](Renaming.md) preserves its free input and [Ambient](Ambient.md) removes the auxiliary hypotheses. [OpenTarget](OpenTarget.md) includes a positive control using a free variable. An instance with c and r as actual term variables is well typed and fails the required law.
- A reader proposed passing A = ∀Z.(X→Y)→Z through a polymorphic identity and then applying the returned value. [Compounds](Compounds.md) checks that two earlier names in a private operand may be used together by local code without emitting any new written gate. [The distinction](../../../notes/trace-replay-117.md#the-direct-argument) matters for the no-merge argument.

[Compatibility test](Compatibility.md) records a separate joint replay of the independent occurrence argument and the direct proof. It does not change the dependencies of this check.

## Audit boundary

[assemble.py](assemble.py) reads local text. It uses the unchanged System F and pure calculi, the inference checker, selected declarations from six existing library files and three short lemmas plus the slot and word definitions from [Origin](../cert/Origin.md) and [Chains](../cert/Chains.md). It shortens import paths and uses the already available `R2Head.smaller` for the decrease on children. [AllPasses](AllPasses.md) replaces the tree-based proof. The optional context argument also uses the structural substitution lemmas in [SupportSplit](../cert/SupportSplit.md). The module list contains neither the larger typed split construction nor any of the speculative chain interfaces. No Git objects are needed.

[verify.py](verify.py) checks [the assembled SHA-256 hashes in build order](sources.sha256) and all imports of [Audit](Audit.md), compiles in a fresh directory with warnings as errors, and compares the [exact axiom reports](axioms.txt). Then `leanchecker --fresh -v Audit` replays the root and its dependencies in an empty kernel environment. Read `Audit.log` to check the actual hypotheses. A successful replay establishes those declarations. A separate review must check that the interpretation of Problem 17 is correct.

The earlier [package and provenance](../README.md) remain available. It includes the inputs for separate historical comparisons and the first version of the direct proof. This smaller route makes no assertion about the still open `TraceChains`, `OneChain` or `Numbered.Needed` interfaces.
