# Recursive-call tests and verification

14 December 2026 · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/475ff163c1ec5eb319f2ed9c6dd3db903482c924) · [Independent checks and limits](../reviews/recursive-call.md) · [Handoffs](../reviews/parallel-integration.md) · [Final GitHub readback](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64)

## Scope

The [public declarations](../formal/FrontierResearch.lean) under `FrontierResearch.StageTests` state the checked conclusions. [C054](../research/claims/C054.md) through [C087](../research/claims/C087.md) separate the conditional and carrier-specific statements. [C090](../research/claims/C090.md) includes four supporting Lean checks. [C092](../research/claims/C092.md) separates a new checked comparison from its ordinary consequence. [C093](../research/claims/C093.md) supplies a Lean lemma for the ordinary theorem [C094](../research/claims/C094.md). [C095](../research/claims/C095.md) and [C096](../research/claims/C096.md) formalize its conditional implication and the iterator test. [C097](../research/claims/C097.md) supplies the previously missing premise in Lean. [The new paper](../output/pdf/joint-carrier.pdf) gives the proof. The two earlier [standalone articles](../README.md#build-the-working-paper) are unchanged from [1974921](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/19749217e30aac46cc456e432fa36b91ec112d46). [Their earlier check](retractions.md) records the standalone builds, rendering and external citation limits. The later findings are in the linked notes.

## Reproduction

From the repository root with Lean 4.33.1 and Python 3.12.5 on PATH, run

```sh
LEAN_NUM_THREADS=1 ./formal/check.sh
python3.12 scripts/check.py --experiments
```

The ordinary checker and formal checker have separate receipts. Run `python3.12 scripts/reproduce.py --output <unused-directory>` from a clean checkout for a committed-source reproduction of the ordinary checks. Include `--formal` to run the repository's formal audit with it. The standalone command above adds the fresh replay.

### Root

First, at [8a0d283](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8a0d2833de272bdcecffa4a1cebb3d5bdd4616f0), I checked 294 exact axiom sets and replayed all imports with `lake env leanchecker --fresh FrontierResearch` after an incremental build in a clean clone. The later #56 handoff added the single-coordinate failure, typing at all command lengths and the port count. That proof revision is `55115450d50bf2785a108a232c9027fd461de71b`.

### Clean source build

For the eight handoffs and #68 at [5511545](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/55115450d50bf2785a108a232c9027fd461de71b), I cloned the committed tree to an unused directory with no `formal/.lake`. The one-command check used one thread, Lean 4.33.1 and Python 3.12.5. It checked all 297 named results against the exact [inventory at that revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/55115450d50bf2785a108a232c9027fd461de71b/formal/audit.json) and replayed the root with imports. The working tree was clean before and after the check.

| Exact dependency set | Count |
| --- | ---: |
| Empty | 2 |
| propext | 12 |
| propext, Quot.sound | 29 |
| propext, Classical.choice, Quot.sound | 254 |

No extra axiom or placeholder is allowed. The audit covers named conclusions. No hidden premise is inferred from success of an audit. For example `no_trace` assumes its sequence, and `at_target` assumes the entire open split.

```text
b751808ece1a71e8a3091f30ac4c762dcf6751eff37ac0dbd4c005c1c9eb45cf  formal/FrontierResearch.lean
703628e6e930436afd09ae3034c0bd05563f9b5434f3131489fc77f73d3a5e27  formal/AxiomAudit.lean
b0fd208683ebbd8bd445d0abfc671e346425db0254e1812e870c770051ae2ddb  formal/audit.json
```

### Clean reproduction

At [0c18447](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0c18447bbf9334c427a5266198b082e90584d406) the ordinary reproduction command recorded 866 source hashes. Its 35 infrastructure tests and [43](../experiments/records/E001.md), [84](../experiments/records/E002.md), [63](../experiments/records/E003.md) and [190](../experiments/records/E004.md) checks passed. Formal was `NOT_RUN` by this command and checked separately above. Local receipt SHA-256 was `e33f226ea3ef31148403f0386079ead3f45055d278e2be492ea75d4ccc910bd6`. The original question, both PDFs and both standalone sources matched [the verified article release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/19749217e30aac46cc456e432fa36b91ec112d46) byte for byte.

I rechecked the generated index, scope and references. The record generator requires a colon in each record ID header. An earlier draft used a different delimiter and was rejected. A local link test caught a missing section number in the new E004 reference. Both were corrected before the successful committed-source run. [Issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the public revision, links and CI separately.

### The two probes and final root

After [the #69 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3d13f880a33212ddb9d34bc6674fb8a0baa63776), I fast-forwarded that same clean clone to [d020dc8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d020dc814bde0716f0f48f8675939705d582e36e) and used one thread. The build reused the checked imports. The fresh kernel replay read them again.

```sh
cd formal
export LEAN_NUM_THREADS=1
lake build +FrontierResearch
lake env lean AxiomAudit.lean
lake env leanchecker --fresh FrontierResearch
```

At that revision all **300** distinct names had exactly their [listed axiom sets](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d020dc814bde0716f0f48f8675939705d582e36e/formal/audit.json). The counts were 2 empty, 12 with propext alone, 30 with propext and Quot.sound and 256 with propext, Classical.choice and Quot.sound. The extra control uses propext and Quot.sound. The separation and agreement-at-bottom extension use all three. The full fresh replay passed. The checkout stayed clean. GitHub's clean build is checked separately in [#64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

```text
1c8622ac71be2027ae1bad678e0a315e77c48264b6c6fd40d706bb1ca2155135  formal/FrontierResearch.lean
528f3a770f744a356bc756ec9fb2297ecd4de62dd4d0a281f566508ad8ccc3d7  formal/AxiomAudit.lean
53496f25da1f39a45b6445a5541a396845db47beec5302811beadb5b00ac7bb1  formal/audit.json
```

The initial test used `sel` for a selector indexed by a number in a namespace where it takes a type. On the reader side it also left the local environment folded. Qualification of the selector and expansion of that environment fixed both checks. The final [file](../formal/FrontierResearch/SharedIteration/Probes.lean) uses the original constructor unchanged.

### Committed-source check with the probes

At [061c397](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/061c39706878201ac0fa95b87554225c183c6208), the ordinary reproduction command verified 870 tracked inputs in a clean copy. The 35 infrastructure tests and four groups of 43, 84, 63 and 190 checks passed. The ordinary receipt reports formal as `NOT_RUN`. The three formal hashes above cover this same proof. Receipt SHA-256 was `d6362c7ce5d312c4188546a5884bfda47add9d5c4f5fbfb6d34bdddce16a5971`. The [main record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) gives the public commit, GitHub checks and readback after adding the review. Neither paper changed.

### Quantified reader with two observations

The [quantified module](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/93e30efc10fbdbbe2784c75c06b64ea3ebccaab9) and [four public statements](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/714e787e78cb7bae4c8663d476e28d0326a8fa4b) extend that checked tree. The latter is the proof revision for [C064](../research/claims/C064.md). I repeated the four commands above in the same clean source clone with one thread and reused the existing build outputs. The build completed with 460 jobs. The exact audit passed for **304** names. The dependency counts were 2 empty, 12 with propext alone, 31 with propext and Quot.sound and 259 with propext, Classical.choice and Quot.sound. The control contributes to the two-axiom count. The finite test, constructor condition and joint result contribute to the three-axiom count. Fresh kernel replay with all imports passed. There were no local edits.

```text
6900d1764483a81c4443b451559959aad0b9cdeb927bb820488a4bb8eaa18eb9  formal/FrontierResearch.lean
bf0a5ccc04dc5296af9867bf8a9a8d90b98def749f90e5668f869a9f11f2c04e  formal/AxiomAudit.lean
8f9f1dd4714bc0f79e71e4bbb8f57c22ccadf58b7143a8c68e896e9bffb26fb5  formal/audit.json
```

The first attempt to rewrite the bottom value used N where the goal displayed `form (H a)`. Changing the displayed type by definitional equality before the rewrite fixed the check. No extra equality premise was added. The [proof](../formal/FrontierResearch/SharedIteration/Quantified.lean) does not assume the ordinary simulation of #62.

The ordinary reproduction command at [67d4807](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/67d4807b017d4bc9c37438521bd3f023cb276957) recorded 874 inputs. All 35 infrastructure tests and the four groups of 380 checks in total passed. Formal was `NOT_RUN` in the ordinary receipt and checked separately above. Receipt SHA-256 was `a03ac4576cf98382838f9e36f62e858319db75bc10b5224dc600ca0ce47f3f7f`. The article files and the original research question were unchanged. [Issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the final public readback and separate clean build on GitHub.

### One constructor and two tests

The [#71 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/71#issuecomment-7681447783) and [#72 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/72#issuecomment-7681562356) are both in [9f7cd47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9f7cd4784a97cac3f690b52669daeda601438150). The scoped builds of `FrontierResearch.OpenQueries.Escape` and `FrontierResearch.HandlerProbes.Exclusion` passed. In a clean clone with the previous Lake cache, I fast-forwarded to that proof revision and ran the root build, audit, exact set comparison and `lake env leanchecker --fresh FrontierResearch` with a single worker. All 310 named comparisons and fresh replay of the root and imports passed. Two declarations have no axioms, 12 use only `propext`, 32 add `Quot.sound` and 264 also use `Classical.choice`. Of the six added here, `open_query_reader` uses the two-axiom set. The other five use all three. The exact declarations and sets are in [audit.json](../formal/audit.json).

```text
2a57efd098c512111312f2fc6d3fc7170bf5940c060ad70264bd9e32356352b7  formal/FrontierResearch.lean
ed6354c7a490f3363c623c2c34ed7bb96f7a51f1cafed7608f7fc228b4303b3d  formal/AxiomAudit.lean
dc974e720bfda28fc7337b6579aaf4cd9dc87217a8e5e101630df0da124ec9bf  formal/audit.json
```

Initial checks of the #71 argument failed because D resolved to a decoder instead of the semantic domain, a tower induction included extra assumptions, and rewrites skipped intermediate applications. I qualified the domain, proved closure separately and exposed the terms before rewriting. The failed *mathematical* proposal is separate. [C065](../research/claims/C065.md) refutes passing for some list in the original policy. The [new proof](../research/claims/C066.md) checks a different policy.

The ordinary reproduction at [1850724](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/18507246fc48ea2e4ff933fffd8e6172c50b67ec) used a clean source copy with 888 tracked inputs. All 35 infrastructure tests and 380 example checks passed. Formal was `NOT_RUN` in this ordinary receipt. The formal audit above used the identical Lean files. Receipt SHA-256 was `4644449c625de7404ee8bd7e2698c0713f619763eee28b289e6eafad6cdc2351`. The [integration record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) gives the final public revision and CI links.

### Samples visible at inspect

The [#73 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/73#issuecomment-7682101168) is part of [7562361](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/75623619d10173bcc56837a6790ae08ca7384777). The scoped build through `FrontierResearch.LivePackage.Samples` and the four wrapper checks passed. In the clean clone with the previous build cache, the combined root build, comparison of all 314 exact axiom sets and fresh replay of the root with all imports passed on Lean 4.33.1 with one worker. Two results use no axioms, 12 use `propext`, 33 add `Quot.sound` and 267 also use `Classical.choice`. Of the four added results, `live_reader` uses the two-axiom set. The other three use all three.

```text
db4204253ae29caab10117e71cafefbd135c31e610a47ede8f361d0c978dd6cd  formal/FrontierResearch.lean
8753884c44e8d30e4a5fa0fd184d334e36aa978dfd0440b3ee4c8ae0784bb888  formal/AxiomAudit.lean
5b965ddeb6a1e97e270d4bc895e542da059da0897cc46b440929bf2b024c47ee  formal/audit.json
```

The first check passed the list of types to the gate instead of the list of samples. The initial two applications of the policy theorem also left the policy implicit where Lean could not infer it. I corrected the argument and gave the two policies explicitly. All three changes are in the checked files. The [independent readings](../reviews/recursive-call.md#using-the-supplied-package) distinguish failure of membership from failure of full recursion.

Committed-source reproduction at [8173f56](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8173f568cc3620c52d7852ed54a66c05283e5a80) passed with 898 tracked inputs, 35 infrastructure tests and all 380 example checks. Formal was `NOT_RUN` in that ordinary receipt. The separate formal check above covers the identical proof sources. Receipt SHA-256 was `76dd559276b466d2cbe34f8551ea492c95276573fc326b10d41fe235cf72a29e`. The [integration issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the final public commit and checks.

### Fresh type at the iterator field

The [#74 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/74#issuecomment-7682413099) and [combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/55443fc76b1509adca3244862fc647338f697154) give the formal result [C068](../research/claims/C068.md). The builds through `FrontierResearch.FreshField.Calls` and the four final wrapper checks passed. I repeated the root build and exact comparison in the clean clone with its prior Lake cache. The run used one worker with Lean 4.33.1. All 318 names and the fresh kernel replay of the root and all imports passed. Two results have no axioms, 12 use only `propext`, 35 add `Quot.sound` and 269 also use `Classical.choice`. Of the four added results, `fresh_control` and `fresh_edge` use the two-axiom set. The other two use all three.

```text
ed06ec8099ce4aa77efa9e7ab3bacb1750d20ecf3dc2d8330954a1f50071bf38  formal/FrontierResearch.lean
63b4fec9f89b433c15958e13d6a812335d25189a3ce85d21ae305b2227242d56  formal/AxiomAudit.lean
94acada213427f305684f5567c57886534788255c5daca914188d4189177967b  formal/audit.json
```

A preliminary rewrite stopped before reaching the tag of the type application. Exposing the two remaining expressions repaired it. The first wrapper test also encountered an ambiguous P and an error placeholder in that failed scratch result. I qualified `Joint.P` in the wrapper before adding it to the root. The final audit rejects any such placeholder.

The theorem `fresh_no_calls` has a syntactic conclusion. It excludes the infinite sequence, with no antecedent asserting the proposed open equation. It does not prove that such a sequence must exist if the original equation holds. That argument is in [C069](../research/claims/C069.md) and the [review](../reviews/recursive-call.md#fresh-field-readings).

At [3b09291](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3b09291a5d1db19edc104c4b91d0457ac9449192) the committed-source reproduction checked 905 files in a clean copy. All 35 infrastructure tests and 380 example checks passed. The formal entry in this ordinary receipt is `NOT_RUN`. The 318-name comparison and full fresh replay above cover the same proof sources. Receipt SHA-256 was `e1a93d89852ee98882dd65a22f716229e6426a9d58680d0cfd5ada83b95847fb`. The [integration issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the public main revision and CI results.

### The exact step and the live constructor

The [#75 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/75#issuecomment-7682905487) and [#76 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/76#issuecomment-7683448523) are combined at [01d7db8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/01d7db84a1581c970be64bc01793d13c806922c8). The formal tree adds three modules under `ExactStep`, thirteen under `Layered`, and six root statements with their exact axiom lists. Of these six, `exact_control` uses `propext` and `Quot.sound`. The other five also use `Classical.choice`.

- `exact_cut` and `exact_samples` are implications under explicit assumptions. `exact_control` shows why the original observations do not determine identity.
- `layered_control` checks admission and a failing probe at every description. `live_exclusion` has just the closed typing premise for R. It specializes [the more general Lean theorem about the type of R](../formal/FrontierResearch/Layered/Exclusion.lean) to the body P. `live_inhabited` checks a typed term of that type, its failure and the two weaker open equations.
- The first local elaborations needed corrected names for the joint types and checker, an explicit environment reduction at the bottom reader and a corrected line break in the label proof. Only corrected files entered the combined proof. [Independent readback](../reviews/recursive-call.md#two-interpretations-of-the-live-handler) distinguishes this proof from the ordinary argument for extracting a sequence of calls.

The clean verification clone advanced from [55443fc](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/55443fc76b1509adca3244862fc647338f697154) by fast-forward. The build reused unchanged local products. Execution used `LEAN_NUM_THREADS=1 ./formal/check.sh` with Lean 4.33.1. All 324 exact axiom checks passed, as did ordinary replay and fresh replay of the root and every import. The [committed-source reproduction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8613514ba7a08824a0a6f76202bda3ba1867d722) checked 926 source files, 35 infrastructure tests and four experiment groups. The formal checks ran separately.

```text
9382e32b22216a2a92d85fa2266bf6b21c65d20d2ca33e3c26b42b492eb1c824  formal/FrontierResearch.lean
d12b1b93aaf166e012458937c6712eea7e5d09dbd1d951f26ac14441fd2fa8df  formal/AxiomAudit.lean
50417fff3356a54579f8804efbf7c128d311c10a097bcd61ded48dd7fda94cf6  formal/audit.json
ce29507c42e4c943330f1ad34c1a65bf7b485a5dcbd3f2130038e97f02e54b8c  formal/FrontierResearch/Layered/Exclusion.lean
```

The [integration record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) identifies the public SHA, clean-source reproduction, branch checks and GitHub runs. The papers and their paths are unchanged. These results appear in the linked proof notes.

### Pointwise reply

The [#77 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/77#issuecomment-7683912221) at [bd69b1c](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bd69b1c965dcd897b6a12e6ae15b89b068830166) adds five modules. An initial elaboration of `atArg` needed one more application expansion before rewriting the two moves. The corrected [witness](../formal/FrontierResearch/ReplyRange/Witness.lean) quantifies over the upper handler. The [new root](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1e3de006f4c058466d48032bc921a0cb5239173d) specializes no arbitrary constructor theorem. `reply_control` and `reply_range` use `propext` and `Quot.sound`. `reply_read` also uses `Classical.choice`.

The clean local clone advanced to this revision. From `formal/`, with `LEAN_NUM_THREADS=1`, the incremental `lake build +FrontierResearch` passed. The output of `lake env lean AxiomAudit.lean` matched all 327 distinct entries in `audit.json`, with no placeholder axiom. Fresh replay of the entire extended root passed with `lake env leanchecker --fresh FrontierResearch`. The main GitHub workflow checks a clean build with ordinary kernel replay. The local run reuses unchanged modules.

```text
8a3cd1e0bab446d17a880016e0d1ceb1db69b94552be4c80127cbbe5ba2e4184  formal/FrontierResearch.lean
77e993188a928e222d89c68719fd7d0dc898f14ad5b1a5abb8a3d36599abd6e9  formal/AxiomAudit.lean
1f6ddc9879c5019518a3ef609d2bf6abfa2f8e7dc8718138fd96319aba9b62d6  formal/audit.json
e1b54705b84ab75264850816884a5cae0c49529ccc99435b1d4838428fc5a00f  formal/FrontierResearch/ReplyRange/Witness.lean
```

### Two reply families

The [#78 handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/78#issuecomment-7684197280) at [6690a97](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/6690a97411d908a6fd6f66148bb94fb88f41d32b) adds three modules and generalizes the four admission files while retaining the original conclusions. In the first elaboration of the tag control, expanding the tag reporter everywhere also expanded it in the argument environments. The final proof rewrites only its application. This preserves the closure proof for all three actual arguments.

At [eb33e2e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/eb33e2ed63430a5fa387fb1c1446bd8c5ae8012b), the clean local clone fast-forwarded from the previous checked proof. With Lean 4.33.1 and `LEAN_NUM_THREADS=1`, `lake build +FrontierResearch` rebuilt the four modified modules, the five dependent ReplyRange modules, the three additions and the root. The other imports were reused. The output of `lake env lean -j1 AxiomAudit.lean` matched all **332** distinct entries exactly. Each of the five new exports uses only `propext`, `Classical.choice` and `Quot.sound`, with all three present. No placeholder axiom appeared. Full kernel replay passed with `lake env leanchecker --fresh FrontierResearch`. The source checkout stayed clean. See [#64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) for the separate clean-source, CI and public main results.

```text
30592ca4778681de05225da979324a7571b5298f79eed1304a812d9ac4b1c0cd  formal/FrontierResearch.lean
5b2a716c81eca69ff180e0bb6ec9fcbb38a4eacefe11387128dbf5cec5841984  formal/AxiomAudit.lean
77161901a5652512b1ae2a9c06a282c3f609e475c9bdb4edcaed67152a95aca0  formal/audit.json
79c78da934f54eb8e0aa8ad27511df092e6babe4835799fc2f75f0da8130e6a6  formal/FrontierResearch/Layered/Admission.lean
39aca620a9bfd21417f6f376b24972a71f0441c9c8456bf0113e6935311720b6  formal/FrontierResearch/Layered/Environment.lean
f6e4d583a720cc3f65e7f4804a0074d88a98e0678d279ca3e5e3b0bff773c037  formal/FrontierResearch/Layered/Exclusion.lean
bb5052340dee4d3f5b2750dfa948570c9f8a3a7f0cc20bc6b2b946f060d17697  formal/FrontierResearch/Layered/View.lean
bef6982ecbbeeb5ee3360f94b65dc906220ebacde9542ce11323d21a7dd93d25  formal/FrontierResearch/ReplyFunctions/Examples.lean
de4be243d8a755df3e32c8b975cd6169508ec22edafc8f757c45eb72ebee00ab  formal/FrontierResearch/ReplyFunctions/Range.lean
dcbc5c3c176a11414da99e6882f55e3c1af94c7811da9e99499b3d4bc9620bf2  formal/FrontierResearch/ReplyFunctions/Shell.lean
```

### Constant and varying packages

[The #79 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/79#issuecomment-7684529715) at [0b614d1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0b614d1a57d02becc792aa44f6753fdfe655ea47) generalizes five files and adds five modules. [The #80 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/80#issuecomment-7684559156) at [ac4f6a1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ac4f6a1b00438a4082292b224c9f71faddc7948c) adds six modules. I verified all 18 handoff hashes in sequence. The combined root at [d41c806](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d41c8061f1e0c7476b238f49ae36c65e21e5f2d6) retains the original exports. The subsequent note clarifies the index of D without changing a proof file.

PASS in the clean local clone on Lean 4.33.1 with `LEAN_NUM_THREADS=1`. I advanced from [eb33e2e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/eb33e2ed63430a5fa387fb1c1446bd8c5ae8012b) and ran `lake build +FrontierResearch`, `lake env lean -j1 AxiomAudit.lean` and `lake env leanchecker --fresh FrontierResearch` from `formal/`. The build rechecked the modified modules and dependents, all eleven new modules and the root. It reused unchanged imports. The fresh replay covered the whole import tree. The working tree stayed clean.

All **342** named declarations had exactly their [listed dependencies](../formal/audit.json). Two use no axioms, 12 use only propext, 38 use propext and Quot.sound, and 290 use propext, Classical.choice and Quot.sound. Each of the ten new exports uses those three. No placeholder axiom appeared.

Initial checks caught a name collision with `read`, an unfolded predicate in the range proof, a dependent induction hypothesis when computing the maximum, and two name collisions in the syntax and pointwise modules. Qualifying names, restoring the predicate, clearing the unused dependency and specifying the two compared environments fixed the checks. The [review](../reviews/recursive-call.md#arbitrary-type-arguments) records the substantive rejected type assignment and its repair. See [#64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) for the committed-source reproduction and public CI readback.

```text
215f0c11236ec06b875a871681d16bac3d4e2f00fe71617c2a3de1fd50eeebbc  formal/FrontierResearch.lean
3d425b0e86c7138b447333eab8c38d607dd6ca067740a24d1ff48cfb6a67b532  formal/AxiomAudit.lean
4f824174ed39eb0c378a92013f6cad46f01b9de1b471e08f34cf43c44456139d  formal/audit.json
10c94f1293e07bdb6c530c85767fa0292e3ea758da665cdff1149607a84dc4c5  formal/FrontierResearch/ReplyGrowth/Cases.lean
c1d1d8d0e3dd473b80b5013d56cab497a6a054de025ea3fa81b82758abd858f3  formal/FrontierResearch/ReplyGrowth/Limit.lean
cd19f389c9209ded8954e0d232f6b074e5487173280e3e258cf31ae361f9c83a  formal/FrontierResearch/ReplyFinite/Pulse.lean
0e08492a48bcc8ffc3cda8c4ed2757b169ec9755378324d5ecfeb7accf82a828  formal/FrontierResearch/ReplyFinite/Syntax.lean
a81cc39c976e75f19e54caa81056a8bd9f87d0416bafa5ad6f374ee080393d85  formal/FrontierResearch/ReplyFinite/Pointwise.lean
0ac5f32e506376a743cc81569ba71c5cccd0ccfd794f674fd3b8b24a6083d305  formal/FrontierResearch/ReplyFinite/Combined.lean
```

### Testing the first map

I verified the seven hashes of [the #81 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/81#issuecomment-7684801567) at [04a8759](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/04a87599811aa2fb3306fc5bb36f43f272202e01) before adding four exports at [a051434](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a051434b9ba3237b0b48cdaa0ff8f4f1f788db29). The [readings](../reviews/recursive-call.md#testing-the-first-map) check the order of choices and the distinction between a counterexample to a sufficient condition and a counterexample to an exclusion.

PASS in the clean local clone advanced from [d41c806](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d41c8061f1e0c7476b238f49ae36c65e21e5f2d6). With Lean 4.33.1 and `LEAN_NUM_THREADS=1` I ran `lake build +FrontierResearch`, `lake env lean -j1 AxiomAudit.lean` and `lake env leanchecker --fresh FrontierResearch` in `formal/`. This rebuilt the six new modules and root, reused unchanged imports, and replayed the whole import tree. The checkout remained clean.

All **346** named declarations matched their [exact axiom sets](../formal/audit.json). Two use none, 12 use only propext, 38 use propext and Quot.sound, and 294 use propext, Classical.choice and Quot.sound. Each new export uses those three. No placeholder axiom appeared.

Initial elaboration failed when the shift rewrite selected the wrong binder. I specified the inserted type and term variables explicitly. The comparison also required unfolding the earlier call and shifting the two environments separately. The final proof compares the complete graph functions. See [issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) for the final committed-source reproduction, public revision and CI.

```text
6a9130f9a996b9f878bd631bec3a03903e7ffc368071b073bd68543e44d93249  formal/FrontierResearch.lean
948306ac26e254cde72a2e8c815bd5c37a7d64b06966083bff08bd7c5b6b5f47  formal/AxiomAudit.lean
1cb5cbbd43787d3ee7d39f196883930938999a8d5d7d9a66bc716863b93e37db  formal/audit.json
ebacec3afef721b6164afcdd5e951b5e117595efcaf3ceec4a075711561a4318  formal/FrontierResearch/ReplyArguments/Failure.lean
a438485826524952c8818a050e299f9703c6858e751fc63799886671d315734e  formal/FrontierResearch/ReplyArguments/Inspect.lean
02071663a76670aaa501d5022ba10c210299cb4fa6b0876f36a5670e330f5454  formal/FrontierResearch/ReplyArguments/Necessary.lean
f48b6e6a270b9e5b34db1cd0c2452c3b0195281d175293cb5f5a9307646d44db  formal/FrontierResearch/ReplyArguments/Operation.lean
0c6af9cac6f360be67a8860d7d5f3eae0252b898fce910f4a4217a62ae915416  formal/FrontierResearch/ReplyArguments/Separate.lean
c4a5b7d93058e9071a3c9136ef48b94092820c103fcc94ae8eb5b815938fd71d  formal/FrontierResearch/ReplyArguments/Term.lean
ec974bff93a04d6c2e994245382ca4caf2ee2c30300e88492263996eefd6e701  notes/reply-arguments.md
```

### One fresh tag

I verified all ten SHA-256 hashes in the [#82 handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/82#issuecomment-7685174757) at [433938e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/433938e82898c770f9238301041caa5fa27e8f30). The [independent readings](../reviews/recursive-call.md#one-fresh-tag) led to clarifications in the note after the release. The formal edits for this stage are the nine new modules and the six statements, audit and guide added at [9d823d8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9d823d86ba10021466b8a89fb13b8251c6ec0fde).

PASS from the clean clone advanced from [a051434](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a051434b9ba3237b0b48cdaa0ff8f4f1f788db29). With Lean 4.33.1 and `LEAN_NUM_THREADS=1` I ran `lake build +FrontierResearch`, `lake env lean -j1 AxiomAudit.lean` and `lake env leanchecker --fresh FrontierResearch` in `formal/`. This reused unchanged imports, built the new modules and replayed the whole import tree. The checkout stayed clean.

All **352** names matched their exact axiom lists. Two use none, 12 use only propext, 38 use propext and Quot.sound, and 300 use propext, Classical.choice and Quot.sound. Each new export uses the last set. No placeholder axiom appeared. Initial checks needed an explicit case split in `atFan` and more precise congruence and rewrite steps under binders. No claim relies on bounded testing.

```text
2b884f49f6c1145739e8caa9d594c46186e91b2e2d8ac06b6f6d10508b1f0901  formal/FrontierResearch.lean
e7894f6860fcfb2001b33a30f666cb83788ac27e9248972ecac86ee415f05ef4  formal/AxiomAudit.lean
f43f994bf64c8cf9ede17efc6198b7277b16ffcab652c6fdaf79364e81455511  formal/audit.json
88bd09ef97393f3e9ffac2858b7b449f4d6bcc5d475980b755e29520967691dd  formal/FrontierResearch/Cofinal/Bounds.lean
ac0c10e2994301160a2fbc3352ec26cdb208083733fe41612534c779401e48e1  formal/FrontierResearch/Cofinal/Context.lean
8ddf705d6cee737455682cb43c9809e6793454e309e0a691b6ff9ac8e3db8e68  formal/FrontierResearch/Cofinal/Control.lean
4959bddb548f088c70a5f8113982607d86adc89e5f6909213cfac9b56b1b22e2  formal/FrontierResearch/Cofinal/Example.lean
f5ecc8f01422450d65b40609091e7b57f5189a5b2b92d2c1037b70fd78b182ab  formal/FrontierResearch/Cofinal/Exclusion.lean
d00a1d1f19d67b6ebaafb7a2ea1056a93246dfed4eeffbe94e6ca83bd2cb5a0a  formal/FrontierResearch/Cofinal/Policy.lean
95cca5bebc1c12dcdd4011665a642bd6e1a4907752060027f963c3a8eeb66a8f  formal/FrontierResearch/Cofinal/Probe.lean
b7d5dbcbcfd4f030ac35e7a3353138897800737b5221a45611fce9d387dc7309  formal/FrontierResearch/Cofinal/Signal.lean
cf87702166b8c072009a4548adec6f721f4b7602a49f26277c36d3f6c8ccbf2e  formal/FrontierResearch/Cofinal/Transfer.lean
c4e27742863a83cf7d2730f1078a87c8d16234aaa331acc2f62e013c95c900ec  notes/cofinal.md
```

### Fixed earlier inputs

I verified all eight SHA-256 hashes in the [#83 handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/83#issuecomment-7685384843) at [66c9d7a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/66c9d7aee8e19c4ad0dee738209216b751df1c50). The three generalized modules keep the earlier tests available. The four new modules and six exports extend this tree at [cdb9178](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/cdb91782b27a8e586fdb819861a27aae3815e318). See the [two readings](../reviews/recursive-call.md#fixed-earlier-inputs). The proof changes at this stage include the shared modules, so the previous result was rechecked along with all its dependents.

PASS on the clean clone advanced from [9d823d8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9d823d86ba10021466b8a89fb13b8251c6ec0fde), using the three commands above. Lake rebuilt the affected imports, including all nine modules from #82. Fresh kernel replay covered the full import tree. The checkout stayed clean. For the combined tree all **358** names matched the [exact lists](../formal/audit.json). Two use none, 12 use only propext, 38 use propext and Quot.sound, and 306 use propext, Classical.choice and Quot.sound. The six new exports use those three. No placeholder axiom appeared.

The initial example passed an extra argument to `Conv.refl`. The second example needed the exact closed graph value in the nonbottom test. Both focused checks passed after those changes. [Issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the committed-source reproduction, public main comparison and CI result.

```text
36ddf3e10abb61ba2fdd3fa8b9279887eba4a84c30ecb60bcbd70eba84759408  formal/FrontierResearch.lean
b94145b0c7a8115f1c90829cee294757d1fe832fa59e68ec1046606c75a8d11d  formal/AxiomAudit.lean
0c60e66af07837fc1f419d7f9759e979a6ae42217df58cfeb7aa6610b1a3c800  formal/audit.json
71d0f328442078709424678cfc4d9a5d80daba6c1be3f892e3c31e8692fa824c  formal/FrontierResearch/ReplyFunctions/Shell.lean
379e35e7f58a6c3c1f53ddfc243680df7fa31acd47df5e0188af3df139304db0  formal/FrontierResearch/Layered/View.lean
993dedfc58dca1b6403c5efbb17f625a095e4cb9797887d1a72b63b91675b97e  formal/FrontierResearch/Layered/Exclusion.lean
20d3137ca21166e8be5f54d0b6d69513d3f991754dce3df1a280de869c14e9e1  formal/FrontierResearch/FixedPrefix/Example.lean
3a3824d8f5822d59f1e6e0d9cafa03cbb67b324d1e12374e1822703720b34970  formal/FrontierResearch/FixedPrefix/Forced.lean
4107505a73e37de92e8b35fe8803c1234bde14e73b5d2380051745de80ad22ce  formal/FrontierResearch/FixedPrefix/Masked.lean
662d162633b52cebff219eb336ee97dca4d8f4f0a467568e472e8915083a6bc5  formal/FrontierResearch/FixedPrefix/Separation.lean
ae53fb5428ed343ea2ef699d6b9b4399e4ee18373463f90e9885c0a89783cdda  notes/fixed-prefix.md
```

The hash lists above describe the respective proof revisions. The integration clarifies both ordinary arguments after review without changing the Lean files. The final notes have these hashes.

```text
cbdb571659ab7650e206626fd4aa54afe75de8a08d65619b5e18533759154403  notes/cofinal.md
f4cddd3639d5fe0fb51489a32b19fbec4bae494ba04ad09024aee7068e9b5bde  notes/fixed-prefix.md
```

### One choice before every handler

I matched the nine SHA-256 hashes from the [#84 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/84#issuecomment-7685808247) at [d08a046](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d08a0460d623be2d53fc3942c1221c727bdd3c5a). The [combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f901706f22d9ed36b5c503593ee8d7d2eef1830a) adds seven public statements, the corresponding audit entries and a guide. See the [independent assessments](../reviews/recursive-call.md#one-choice-before-every-handler) for the scope of the result.

PASS in the clean local clone advanced from [cdb9178](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/cdb91782b27a8e586fdb819861a27aae3815e318). With Lean 4.33.1 and `LEAN_NUM_THREADS=1` I ran `lake build +FrontierResearch`, `lake env lean -j1 AxiomAudit.lean` and `lake env leanchecker --fresh FrontierResearch` in `formal/`. The build reused unchanged imports and built all eight new modules and the root. Fresh replay covered the whole import tree. The working tree remained clean.

All **365** audited statements match the [exact axiom lists](../formal/audit.json). Two use none, 12 use only propext, 40 use propext and Quot.sound, and 311 also use Classical.choice. The new exports `tag_limit` and `bottom_probe` use propext and Quot.sound. The other five use all three. No placeholder axiom appeared.

The first attempt at the admission proof rewrote the constructor inside the policy as well as in the goal. The rewritten value was only propositionally equal to the original, so the hypothesis for the earlier handler no longer matched. The corrected proof rewrites only the fifth argument of the upper judgment. Other initial elaboration failures involved binder types and ambiguous names shared by the two interpretations. Explicit types and namespaces resolved them. No predicate equivalence was assumed. See [issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) for the committed-source reproduction and public checks.

```text
64e4f5bbb9248beae5e26ccfe622fbe86df2bf66a6476057311d38080b84e860  formal/FrontierResearch.lean
5729473c91595601ca9bc080e6e8ea12c56ec5c11bd1a6fbacfefa8d788618bb  formal/AxiomAudit.lean
c5d0d0a9a3585aa819f00ec7e991a225905a4792ea684113e499bb733a32b1c1  formal/audit.json
c96979576f0515e88b8dcd181f6e19ff636f71cd1152f308e65e90efaf0d4c28  formal/FrontierResearch/PairedProbes/Admission.lean
482b26587197d58590ce50f5c637a2b42ba4b03c7da7a701904c989ce3b5d59d  formal/FrontierResearch/PairedProbes/Choice.lean
7beb04e63b3a016759de25b9d428f40b1721e8b21c994c263cdddced1bb6d24c  formal/FrontierResearch/PairedProbes/Control.lean
727a7d4b9f7600ee85d1101f4bba5d664c687381dd1c56316018853be6fa648a  formal/FrontierResearch/PairedProbes/Forced.lean
539ea0effff6497f0b07701d4d494013faae8a890e5ab46540f700b127a45a75  formal/FrontierResearch/PairedProbes/Guard.lean
d68672846bc0752758f0e871780f917f545a1e0e3b251d49655c5b56645dff72  formal/FrontierResearch/PairedProbes/Policy.lean
9088b1229612b8cd9a19e4dcb7146acc841c8aa2108d867e6d5a73b229718eba  formal/FrontierResearch/PairedProbes/Record.lean
8c6bf727afd48688465c35720b28677222869dcdf4d404e733a4ecdff920640d  formal/FrontierResearch/PairedProbes/View.lean
fa2534d177c1afb53fa15516f2db425ef4b0470d5e540be8ba58984677115359  notes/paired-probes.md
```

The hashes above refer to the proof and its original note. The [revised note](../notes/paired-probes.md) after review has SHA-256 `cbfc2f78f7e017f147ae0890aba82d225a83c90833496bff3ced54f18dcc81f2`. Only the exposition changed. All formal files match the combined proof.

### The child can be fixed to bottom

I checked the twelve SHA-256 hashes of the [#85 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/85#issuecomment-7686222270) at [95d8866](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/95d886610ad70b8246312c218ea5f3522e39b3f2). The [combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/dbaad1e79ef5143c5b153bc23e688e30c99c3c58) adds the six exports, exact audit entries and the guide. [Independent readings](../reviews/recursive-call.md#the-child-can-be-fixed-to-bottom) · [Public checks and committed-source receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS in the clean local clone advanced from [f901706](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f901706f22d9ed36b5c503593ee8d7d2eef1830a). With Lean 4.33.1 and `LEAN_NUM_THREADS=1` I ran `lake build +FrontierResearch`, `lake env lean -j1 AxiomAudit.lean` and `lake env leanchecker --fresh FrontierResearch` in `formal/`. The incremental build compiled eleven new modules and the root. Fresh replay covered all imports. The tree was clean after checking.

The [inventory](../formal/audit.json) matches **371** declarations. Two use no axioms, 12 use propext alone, 41 use propext and Quot.sound, and 316 use those two and Classical.choice. The projection `keep_descriptions` uses the pair. The five other new statements use all three. No placeholder occurred in the final audit.

The first focused compile could not resolve unchanged imports from a partial output directory. Linking the checked imports into its private build path fixed this. An early view draft extended the wrong environment. The corrected statement of the missing trial uses only the original typing. The query carries both until the hit. A test file resolved several syntax names as semantic functions, and the first trial export left `make` ambiguous. Explicit names resolved these errors. Only the final passing exports were integrated.

```text
627b82a6bff3eb4f7e5a366b6f0e8176c58678ff95bb0a1166c0b40904d77df2  formal/FrontierResearch.lean
2b75a1b657a93a2a46dee71fe82472f0b3853cfb3eaf6b2530e779f71748d763  formal/AxiomAudit.lean
7d9457029ef16ba75f52da1f1d136860baa82a7cd006527101d613b7f8adea6f  formal/audit.json
7aa91e68602752933f2af8d8daa59736823de4b01d64d9362edf6985b95b7a27  formal/FrontierResearch/BottomChild/Admission.lean
026792adda27b27af569062fd28860bfcc0f4fe2becf68b5864fc1fbb33b9571  formal/FrontierResearch/BottomChild/Control.lean
d1d5f298f35236cc96a1c2fd75b13a946e16a7d5aa93c1ecd51891ef87d955fd  formal/FrontierResearch/BottomChild/Criterion.lean
c69c90d6fbe1aa81cb3f35a965e13fd3f711079aa4d05d18416535f7484b58d2  formal/FrontierResearch/BottomChild/Forced.lean
e0059a5bf1063b6099cf3a600ccdbf2d1e6a2acf4767d9f778845ab6df5ee14c  formal/FrontierResearch/BottomChild/Guard.lean
f6446fb24fe14011c3a5bbeb4f7a4b973656ceb53df3d4130ad61ea7236d68b5  formal/FrontierResearch/BottomChild/Local.lean
01ac8529adf941db87a2ffe9a38407f75c1111cd7e400523a77b18dafcfbcb6e  formal/FrontierResearch/BottomChild/Observation.lean
77866ce9a2189f81b29e1b6b278c9d445d9977c71536e22d2d2b1f216d4385e8  formal/FrontierResearch/BottomChild/Policy.lean
6df83e28443d7f66b281a4405565bdb4984e9a2d7dcd81a9bb9a4e5865dbe16d  formal/FrontierResearch/BottomChild/Two.lean
de59ab804383e09d858ada477794af32b4db6c2c9cc9fcaccbf3644ceb1fba56  formal/FrontierResearch/BottomChild/Typing.lean
0d6b8eae909636eed13a2f74209d1669cd45bc2fb566dfb4619cefda0ddc1501  formal/FrontierResearch/BottomChild/View.lean
b6b51d203d83f3000291a393d05ecea388b6d81223508144defbbffdffb216f1  notes/bottom-child.md
```

The list gives the hash of the released note. After clarifications on substitution, the second view and the open step, the [integrated note](../notes/bottom-child.md) has SHA-256 `e68296c4e46f74f09b6e568e8ba000e19095162d1d65e175d5d79f15d9bce32b`. No formal files changed after the combined proof.

### All replies at the indirect request

I checked all fifteen SHA-256 hashes at the [#86 release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/86#issuecomment-7686694058) [aed6885](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/aed6885ae65cba302836cd6b68480d6368b29bf8). The [combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/79a6d26f637585d027557fbc238c6297750de8b0) adds eight root declarations, the exact audit entries and the guide. The hashes below refer to that revision. After review I expanded only the ordinary proof note among those files. Its final SHA-256 is `a15b7a26a7478c0ffa81ae840ce219100f1cd0923206b78477fc93999a083aec`. [Independent readings](../reviews/recursive-call.md#all-replies-at-the-indirect-request) · [Public checks and committed-source receipt](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS in the clean local clone advanced from [dbaad1e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/dbaad1e79ef5143c5b153bc23e688e30c99c3c58). In `formal/` with Lean 4.33.1 and `LEAN_NUM_THREADS=1` I ran `lake build +FrontierResearch`, `lake env lean -j1 AxiomAudit.lean` and `lake env leanchecker --fresh FrontierResearch`. The incremental build compiled the fourteen new modules and the root. The fresh kernel replay included all imports. The tree stayed clean.

The [inventory](../formal/audit.json) matches **379** declarations. Two use no axioms, 12 use propext alone, 42 use propext and Quot.sound, and 323 also use Classical.choice. Of the eight additions, `shared_maps` uses the pair. The other seven use all three. There is no sorryAx. The two proofs share the upper test, the interpretation of the open law and the signal construction.

In the focused draft Lean could not convert the branch of the predicate at the selected row in the proof for the two maps. The explicit equality `if_pos rfl` in [queryOK](../formal/FrontierResearch/AllPredicates/View.lean) now rewrites all three inputs. A different probe and the wrong identity proof were selected by short names. [Single](../formal/FrontierResearch/AllPredicates/Single.lean) uses `Cofinal.probe` and `Joins.ci` explicitly.

```text
1c318a8e81a22fc1cd81c670845fffa54334c86474d9320ec79b5915ac8ea94a  formal/FrontierResearch.lean
d4370f80af70c2b4ecd279d9d340cf31300be5b3c9483b01c4a64c14aebf37f4  formal/AxiomAudit.lean
9a81b14f4a7098c34d462c16c13cd7f0010c13845dc01365ea9d3ec70a7b937b  formal/audit.json
4595ebf4ed20f1beffd2f0a878f9383b5c33cebd219452ab93fa114a664b52c7  formal/FrontierResearch/AllPredicates/Admission.lean
bcfc80d69a2b7db3bd500fc441faaa74b82a399a3183273f48ca1b1ae929a5b3  formal/FrontierResearch/AllPredicates/Context.lean
f1986acbcd5439149826ec851799d4ca02eaca46b82e6388e3d64f9e13666053  formal/FrontierResearch/AllPredicates/Control.lean
aa4f1cd8e05451edbf38a08fce050bf58d7219af83c2e69962ce933565efe97d  formal/FrontierResearch/AllPredicates/Criterion.lean
147a4b3a92617cf14af613857a4bb7256a50d17d6cc9edfd399e920aa65db40f  formal/FrontierResearch/AllPredicates/Exclusion.lean
017e0de1465fbf3fac851c238ea3fbda0b4c50f58705a48d1cfcb4e477176755  formal/FrontierResearch/AllPredicates/Miss.lean
c920764377cf3a81cfdb97ef77be636faac31d055845c7a563ee6deaf66d2039  formal/FrontierResearch/AllPredicates/Policy.lean
00b63574db9e6ac706bae973d9ec9f919114f43c1ae843aae65bd1f8623619c5  formal/FrontierResearch/AllPredicates/Refine.lean
c51ebe27b4f0c7b949abe6d58debd7a9775522da639a8f1bd8a47b8b577083ed  formal/FrontierResearch/AllPredicates/Rows.lean
4a972f756e16db8f052c81521887aeb6da5b7591ff030120804a9c00cd5f94d3  formal/FrontierResearch/AllPredicates/Single.lean
82e4b79c76677446d389e36a3a6a5596788fd3e173c0307fce375b02adfcd1cb  formal/FrontierResearch/AllPredicates/Sound.lean
28934debcc37d947142e48d9cc6b3452011f4809412fdc04a6aa897b99942458  formal/FrontierResearch/AllPredicates/Transfer.lean
61c04cd389bc6db6110a29759bac5db7587ee09f4fe2f8b97f1ccaede73d0973  formal/FrontierResearch/AllPredicates/Typing.lean
c712ff0f9c50f7ff5128eb6650f0232a38cfa10c59143b9cf1428127a223f0e0  formal/FrontierResearch/AllPredicates/View.lean
6b6077e0d3dae02bfa917402b9e05784fab679fe9957d62e8bad15c2a3457924  notes/all-predicates.md
```

### Combining child calls

[Release #87](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/87#issuecomment-7687255124) [6008192](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/6008192869cad6531b57b51249959744bcb7bd0c) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3c7d421683862e623a888ecc149dfe474e85ccbc) · [Review](../reviews/recursive-call.md#combining-child-calls) · [Public verification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS in a clean local clone advanced from [79a6d26](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/79a6d26f637585d027557fbc238c6297750de8b0) to [3c7d421](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3c7d421683862e623a888ecc149dfe474e85ccbc) with Lean 4.33.1 and `LEAN_NUM_THREADS=1`. In `formal/`, `lake build +FrontierResearch` compiled the nine new modules and root incrementally. I ran `lake env lean -j1 AxiomAudit.lean`, checked the exact axiom inventory and replayed the root and imports with `lake env leanchecker --fresh FrontierResearch`. The worktree stayed clean.

The [inventory at this revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3c7d421683862e623a888ecc149dfe474e85ccbc/formal/audit.json) matched **386** declarations. Three use no axioms, 12 use propext alone, 43 use propext with Quot.sound and 328 also use Classical.choice. No sorryAx occurred.

In the focused proof the short name for `Rows.choices` failed to resolve. The control at an arrow needed `Check.ok` to prove well-formedness. A dependent rewrite of an earlier tag under the extended environment failed. Composing the two equalities explicitly fixed it. `callType` derives the type of each whole call from the scope and argument premises.

I checked all ten release hashes. The Lean files are unchanged. The note hash below includes the clarification on type variables and binders after review.

```text
acb49e5ed6b6f4c927812eaec5ab9d47f235aa54438e6a0e18bb2e136cd41b19  formal/FrontierResearch.lean
3d1c816fda5bc51855d92c68656516db8d2730261ff8dfee9d861bb80b479884  formal/AxiomAudit.lean
0694517556f44b9c18b79301a30a811bb329d87f7a85ccd827d2f95379d34048  formal/audit.json
ac4a96c4db1b56c87eeb16e318f056c6762470f3522cb6cb67e5d69f2b260f6a  notes/combined-calls.md
47c046e07c397a5b36e37cad492bf39ac3e4e1e510e38b5f5f5f60360e076832  formal/FrontierResearch/CombinedCalls/Admission.lean
7b1109a00000eb7a59dea76864759b7b1f8c1dc4bdb74839ca1531b16f95a6ab  formal/FrontierResearch/CombinedCalls/Calls.lean
989c283dd23b8d8ca994e4300003e464d55e344dfc23439c9dd75a6d340f18a6  formal/FrontierResearch/CombinedCalls/Context.lean
43306a548e0e10dbe89ed6088099598f4760ad430e293be1c81e795a712b7a95  formal/FrontierResearch/CombinedCalls/Control.lean
3a23062b3f86f1be17f93d190dbf48d0f024d80c78e74e4a617957dd11a11452  formal/FrontierResearch/CombinedCalls/Expression.lean
fcf7a18b14583ec6f208cf0921194ff8a235eeaff62cd4427e2b412738f8f55f  formal/FrontierResearch/CombinedCalls/Family.lean
939a4d221ea236a58fb5ce3ff6c2d685d9a3b38146104b8c67d4c5a54cdb56bc  formal/FrontierResearch/CombinedCalls/Later.lean
186f338231cf88cc628cc5abf8c6fde444c65f8eea3eed83df1f9a74f21cd53b  formal/FrontierResearch/CombinedCalls/Outside.lean
9b8bdd95c9d98aef0419774a6ddaf14188d328c549cad26d2c689ccb2b02da7f  formal/FrontierResearch/CombinedCalls/View.lean
```

### A single literal instance

[Release #88](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/88#issuecomment-7687352251) [77c96be](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/77c96bed5d115005138e01ce6d2907da67c95a78) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ebc46d3dbc86a7e9bd9eb064bfa07a8e09e1f973) · [Review](../reviews/recursive-call.md#a-single-literal-instance) · [Public verification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS in a clean local clone advanced from [3c7d421](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3c7d421683862e623a888ecc149dfe474e85ccbc) to [ebc46d3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ebc46d3dbc86a7e9bd9eb064bfa07a8e09e1f973) with Lean 4.33.1 and `LEAN_NUM_THREADS=1`. In `formal/`, `lake build +FrontierResearch` compiled the three new modules and root incrementally. I ran `lake env lean -j1 AxiomAudit.lean`, checked the exact axiom inventory and replayed the root and imports with `lake env leanchecker --fresh FrontierResearch`. The worktree stayed clean.

The [inventory at this revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/ebc46d3dbc86a7e9bd9eb064bfa07a8e09e1f973/formal/audit.json) matched **393** declarations. Three use no axioms, 12 use propext alone, 45 use propext with Quot.sound and 333 also use Classical.choice. No sorryAx occurred.

In the focused proof the parameters of `Diagonal.legalBase` had to be made explicit. `Rows.weaken` left a lifted N. Direct comparison exceeded 200000 heartbeats. Rewriting twice with the lift equality for the closed type N fixed the proof at the same limit.

I checked all four release hashes. The Lean files are unchanged. The note hash below includes the clarifications about q, closed N and readiness after review.

```text
c0bdcab402dcea249eeccf38f3fffa49ce236a26a2a3c388a6792a706c274283  formal/FrontierResearch.lean
565bda667d71d36692c528139a38244c696b69d9eb654a274926ab4e23265a2d  formal/AxiomAudit.lean
1182a12eea74b991520ea2974ba416ade77a7de12b05d3d84c923ff252b85db1  formal/audit.json
a4eafc89a733f459aec525631afecaf1fb84a09c6e6ee2b4d2d15aed085730b3  notes/literal-test.md
adaba7c6a4e585c25e4e6ea7929d2e5cb68a2dd8e6784865c7f4f72f18a6b59c  formal/FrontierResearch/LiteralTest/Control.lean
65cd81c29d5b1eb8cc3b68a207d6280d6c6e8eb13c203909f3967e9ba3b4b135  formal/FrontierResearch/LiteralTest/Equivalence.lean
6443c50b485cf305a62678cf1905b202ff08724d0241c77a1a25d874f347db31  formal/FrontierResearch/LiteralTest/Term.lean
```

### Selected children and answers

[Release #89](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/89#issuecomment-7687650135) at [55bc118](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/55bc118012fd8e01bcfcec2f964762b367ea6a41) · [Release #90](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/90#issuecomment-7687709573) at [10098f3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/10098f33a5a82b5e0cceaa2ee8be7b2632cfa3f9) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/90c56d4832f5af43b830ed5002ee1d58abe4c8f3) · [Review](../reviews/recursive-call.md#selected-children-and-answers) · [CI and public verification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS on Lean 4.33.1 in a clean local clone advanced from [ebc46d3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ebc46d3dbc86a7e9bd9eb064bfa07a8e09e1f973) using `LEAN_NUM_THREADS=1`. I verified all eight release digests. In `formal/` the incremental `lake build +FrontierResearch` compiled six new modules. In the [first combined root](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2792b40c0cd9482fbdaeffed4e275d12752ba67b), the name `diagonal` resolved to the existing descent theorem. The corrected export specifies `SelectedCalls.diagonal`. Rebuilding the root succeeded. The sources of the six modules did not change.

I ran `lake env lean -j1 AxiomAudit.lean`, checked all 401 exact axiom sets and ran `lake env leanchecker --fresh FrontierResearch` with imports. The clone stayed clean. Three declarations have no axioms, 12 use propext alone, 48 use propext and Quot.sound, and 338 also use Classical.choice. No sorryAx occurred. Of the eight additions, `selected_rule`, `selected_examples` and `selected_typing` use the pair. The other five use all three.

The first focused build shadowed imported files with an incomplete output directory. A separate tree linked to the built imports fixed it. The short name K denoted a term in the kernel typing statement. The checked type uses `Joint.K`. In the export check P was ambiguous. The export now names `F17.P` explicitly where both readers are open.

```text
d2461adc614525f4e5b2df3da98ec450faeed7555208eeb72f3480adf6852251  formal/FrontierResearch.lean
aca8130ab6a0b1a5234fd0970c53b0c875c140b4ce5fa906e2c45778ce67ea8f  formal/AxiomAudit.lean
e1c30c73a160f38e07f6e88372576682875e9d332a949e266d92bc1d12e32c92  formal/audit.json
37ea02eea0925ea25afbef8798dc08725afe80b3375a103aa7609f7e84b34273  notes/selected-calls.md
c12f2fce18b37af50c59a0e78e7dc3ffe343af60f495f85d8d5d7960ac4ba9df  formal/FrontierResearch/SelectedCalls/Controls.lean
1c0c544cdbe7648132dbb63029b3d2b14281006172e0b101352666b62d061253  formal/FrontierResearch/SelectedCalls/Fresh.lean
c7e9aaa12aa5816a4675ce1164ed6f4835cd2ac089daef293ad61c97ce74a16d  formal/FrontierResearch/SelectedCalls/Law.lean
c57f03dc54fe2bc6e95f2ef1ee0049a8573d67b3597ddee5b4608e96df3245e1  notes/selected-answers.md
b8827a7bd2a632aaf260ed2ac7ce0c22c40d2ee45b6d89744393fc5f404c8e9a  formal/FrontierResearch/SelectedAnswers/Controls.lean
f1c3985ee845d1d90343600fbe0e2b5554f3c112e95bf7285d472074ff0e053a  formal/FrontierResearch/SelectedAnswers/Recovery.lean
b0494dfcb2bc15d2272ca07b542e4dd00c0ea10d164a2f5dac68608e9d7d395f  formal/FrontierResearch/SelectedAnswers/Typing.lean
```

### The actual recursive call

[Release #91](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/91#issuecomment-7687861296) at [d8be302](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d8be302eec42ce37af4ff8491f96b1a0cbf4a1a8) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/dd9cc72fb93cba81430b19b20b81757f95af501c) · [Review](../reviews/recursive-call.md#the-actual-recursive-call) · [CI and public verification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS on Lean 4.33.1 in the same clean clone advanced from [90c56d4](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/90c56d4832f5af43b830ed5002ee1d58abe4c8f3) with `LEAN_NUM_THREADS=1`. I checked all six release digests, including the [authorized visibility change](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/91#issuecomment-7687818995) to the existing weakening lemma. In `formal/`, `lake build +FrontierResearch` recompiled that module, its dependent controls, four new modules and the root. `lake env lean -j1 AxiomAudit.lean` and the exact inventory comparison passed for **406** declarations. Three use no axioms, 12 use propext alone, 48 use propext and Quot.sound, and 343 also use Classical.choice. The five new declarations are in the last group. No sorryAx occurred. `lake env leanchecker --fresh FrontierResearch` replayed the root and imports. The tree stayed clean.

In the focused proof, rewriting with `callAt` missed the point until its probe parameter was specified. The first control used an unavailable term cancellation name. [The proof](../formal/FrontierResearch/ActualAnswers/Typing.lean) uses the existing `Packing.dropTm`. The semantic separation requires the full-law hypothesis. The controls do not instantiate this hypothesis.

```text
5dcb583207c9c30ce5ec6d87451cde34b0456d4f79fb08eb946a7879bc8c61a5  formal/FrontierResearch.lean
9802854702ea3bb3be489e861d247a5cc338e034b5b6309c461fd2a1cb62bac1  formal/AxiomAudit.lean
2590fe22105424d92c07cb3380c117f1e0e3f3686a7bab107fc46c024d98b717  formal/audit.json
50811d445e9a93d08be8365ec1eb7405d82d15cc7941b6f7a2e08d1cdcce5374  notes/actual-answers.md
4dbfbbfcd0cff6c8eab80491f2ab01cd03a0434c620ad5f18f82d1b667031a32  formal/FrontierResearch/ActualAnswers/Actual.lean
e2132485e42c7747e0b35120ac755bcde53d3f3ac23dc6d3f964159443d2b65a  formal/FrontierResearch/ActualAnswers/Controls.lean
2087b1cc47c0ab47466025ea0be1aefe09ce2822001d6e39d30947cb943287a1  formal/FrontierResearch/ActualAnswers/Observation.lean
f67c9c63f875059dfe6ed52c1b38cd4b217999f40f2f40a1ec6ee083a9e859ae  formal/FrontierResearch/ActualAnswers/Typing.lean
2f5cac82e85a12bf0547c299b89f62ad3da92d4a3ac6e584006fe367f17728af  formal/FrontierResearch/SelectedAnswers/Typing.lean
```

### Restricted first maps

[Release #92](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/92#issuecomment-7688239749) at [bbfea60](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bbfea60df6911d328cb328e04cef49b5a3bb68de) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/85db42685b72fde6769730545c6f96516b3492ed) · [Review](../reviews/recursive-call.md#restricted-first-maps) · [Public verification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS on Lean 4.33.1 in the clean verification clone advanced from [dd9cc72](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/dd9cc72fb93cba81430b19b20b81757f95af501c). The eight focused modules compiled separately. I checked the nine release digests and ran `lake build +FrontierResearch` in `formal/` with `LEAN_NUM_THREADS=1`. The root and new modules built. The exact audit from `lake env lean -j1 AxiomAudit.lean` matched **414** declarations, with no sorryAx. Three use no axioms, 12 use propext alone, 50 use propext and Quot.sound, and 349 also use Classical.choice. The two new controls `restricted_examples` and `identity_fails` are in the third group. The other six additions are in the last group. `lake env leanchecker --fresh FrontierResearch` passed. The tree stayed clean.

The initial adapter proof tried to cancel two weakenings directly. The inner lift was at the wrong index. [Reverse](../formal/FrontierResearch/RestrictedStep/Reverse.lean) now commutes the lifts before cancellation. The forward example and failed identity test exercise both sides of the range restriction. No full pair is exhibited.

```text
0f3fdf0c3271f296581638f6a63d0a9c91fa0cf4ccd508da5dea4189461a6b10  formal/FrontierResearch.lean
f74c671c2f27f240254919a9e2e5c5af87ffe4776cc061d70c179e3ac87e4da1  formal/AxiomAudit.lean
dac4b5989fc8c808754b4d0869a68fcf8513aacf2fcd4e70789beb84c4aee5b1  formal/audit.json
6301f550e1be7be43759c82c5145ea0723927ad0e84378f9a7e94d00783c07fc  notes/restricted-step.md
e245dcdcc8b05432939e29e9a36ae1b248194ea11b5b03e005f31848f64756db  formal/FrontierResearch/RestrictedStep/Answers.lean
566054348e30fad8ad33fb8f0fb3eab9c6adf907dbc5642d82a9d045ed9be58a  formal/FrontierResearch/RestrictedStep/Controls.lean
21c02109a635a8901611840ed9dc5406401b645124d809b41fdb5b4b8eeaf831  formal/FrontierResearch/RestrictedStep/Head.lean
0e15c386958d24511d42232b9271fb123f4828bb3bf7175678d1a70364d8e4f6  formal/FrontierResearch/RestrictedStep/Interface.lean
e1cadf251c00ac36cd8261abd9c8b400fbb3de9779b1ead54b3588720d382364  formal/FrontierResearch/RestrictedStep/Pass.lean
88b8d2037b65cf38428a19ea669775b61c1f0157c68f611178c186d5e527f556  formal/FrontierResearch/RestrictedStep/Pulse.lean
fa806949beb842c3c8390c42778dbbba67830dd13cdb13a1e2b0673e45ad3589  formal/FrontierResearch/RestrictedStep/Reverse.lean
a073381f8248c7dcf93d22bcb926e77ddc25dbb123a0d57abeb8872cf0bd45ae  formal/FrontierResearch/RestrictedStep/Typing.lean
```

### Passing the function to the payload

[Release #93](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/93#issuecomment-7688555242) at [998bc2e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/998bc2e5418b1bff585ac382f9dca08ca3e62be0) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3b0027433044c40d8f18f3b7174cb0eee9c1743c) · [Review](../reviews/recursive-call.md#passing-the-function-to-the-payload) · [Public verification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64).

PASS on Lean 4.33.1 in the clean verification clone advanced from [85db426](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/85db42685b72fde6769730545c6f96516b3492ed). Five modules and six proposed exports passed focused checks. I matched all six release digests. With `LEAN_NUM_THREADS=1` in `formal/`, `lake build +FrontierResearch` compiled the new modules and root. `lake env lean -j1 AxiomAudit.lean` matched the exact inventory of **420** declarations with no sorryAx. Three use no axioms, 12 use propext alone, 51 use propext and Quot.sound, and 354 also use Classical.choice. The type check `delayed_types` is in the third group and the other five additions are in the last. `lake env leanchecker --fresh FrontierResearch` replayed the imports and root. Git stayed clean.

The initial payload reduction needed the closedness proof at the named graph hval. The typing proof for the special step needed the exact type in the lambda rule. The positive control reduces a variable scope test to 1 < 2 before deciding it. No normalization or confluence theorem enters these six exports.

```text
04d66528c201643f0a003a0359e5546bf81203125b12af75851bccb7be46cc24  formal/FrontierResearch.lean
b9cb36b3609497d8dc5e0b322f08d062437acfb90493bf349b831f9c32af5021  formal/AxiomAudit.lean
a61a8692a8a4d80b225e28ca6c64f0a30ca51321d44d882317342ad595d24b05  formal/audit.json
add13b51ca1a839b87a01ad756cbe738816b4e3cdef5a6b8840541ca4cf92f41  notes/delayed-input.md
0f9f0dfa3a426a728755ed6a88f99c26cb12d90d19ae57ee0788c046c3742b2b  formal/FrontierResearch/DelayedInput/Candidates.lean
8eda1531b8e6640be69205fc18cde48fe7493591ac83c250668ceaf79c4d9c3d  formal/FrontierResearch/DelayedInput/Controls.lean
400e1c58098e246e6880d340252e73018cd80630e6d2ccc15e00c821e547be91  formal/FrontierResearch/DelayedInput/Payload.lean
5c7153ca0d308947a3a2e1db3fd9074bf3497cc09a9d0d6fdf0b8ee401624e5a  formal/FrontierResearch/DelayedInput/Step.lean
4d7b889abc948eeaf95fdee923f3bd6cba0024d874ed9b14e217f7cca7858528  formal/FrontierResearch/DelayedInput/Typing.lean
```

### The two diagonal tests

14 December 2026 · [#95](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/95#issuecomment-7688868228) · [#94](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94#issuecomment-7688946882) · [Readings](../reviews/recursive-call.md#the-two-diagonal-tests) · [Main and CI](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64)

The [fresh-function comparison](../notes/diagonal-argument.md) and [decoded-argument comparison](../notes/decoder-argument.md) are ordinary proofs. The second uses the actual handler, the iterator and the decoder at [this joint revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/2341d62468402e660353cff62c0f1af43afe90fb/formal/FrontierResearch/FiniteSpecialisation/Joint.lean). The first uses the open-term comparison in Section 87. The combined integration checks the source digests below, the registry and index with `python3.12 scripts/research.py check`, whitespace and internal links. See #64 for the clean reproduction receipt. No changed Lean or article files. The previous [420-name replay](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/actions/runs/49219812690) applies only to the unchanged formal tree. No new formal check was run for these two ordinary proofs.

```text
e572431148bf6d6fe7f8ad7b8a88b32a75ff47fec0399e44cfccf2625ca9f23e  notes/diagonal-argument.md
92bd956291369b69bd66e263b6ee8ac14764345d46ba6cb14100649b388a7620  notes/decoder-argument.md
```

### Additional files outside the root

From `formal/` after the main build, run

```sh
LEAN_NUM_THREADS=1 lake env lean ../experiments/selector-reader/Reader62.lean
LEAN_NUM_THREADS=1 lake env lean --root=../results/child-transform ../results/child-transform/ReaderCases.lean
```

I checked both scripts in the combined tree after adding #61 to the seven released snapshots. The #61 test reported eleven axiom sets. The #58 test elaborated and a separate `lake env leanchecker ReaderCases` passed on its compiled output with its output directory added to LEAN_PATH. This last invocation was a normal kernel check. [The worker's record](child-transform/reader-family.md#joint-check-of-the-positive-result) separately describes its fresh run. These scripts and their imported sources did not change when adding #68, the final #56 files, #69, #70, #71, #72, #73 or #74. They remain separate from the root count.

The [new experiment](../experiments/records/E004.md) returned 190 expected results, 6,239 contractions and 177,046 visits. The limits are fixed in the program. A passed comparison of sample terms cannot establish an exclusion for every possible program.

### Preliminary failures

A preliminary command used an unsupported pretty-printing option and a GitHub read from a local clone whose origin was a filesystem path. I read the unchanged declarations without that option and verified the handoff from the actual GitHub checkout. A scratch wrapper first referred to a different `separation` theorem. Qualifying `BooleanPairing.Head.separation` fixed the failed elaboration. [The construction review](../reviews/recursive-call.md) documents the earlier type-index failure. The formal evidence here concerns only the corrected versions.

### The original payload and the actual call

14 December 2026 · [Release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94#issuecomment-7689467916) at [5064b02](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/5064b0232ad52c6fb24704be817650e4c32ab5aa) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c596a458d9c5713258644118a7b73328ea5831c8) · [Independent challenges](../reviews/recursive-call.md#the-original-payload-and-the-actual-call) · [Public main and CI](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64)

I matched the three release digests before integration. The added explanations of index substitution and the two distinct reductions change only the note. The earlier [decoder argument](../notes/decoder-argument.md) now points to the stronger conclusion. The hashes above refer to the earlier revision.

PASS on Lean 4.33.1. The two modules and four prospective exports passed focused checks. In the clean verification clone advanced from [3b00274](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3b0027433044c40d8f18f3b7174cb0eee9c1743c) with one Lean thread, `lake build +FrontierResearch` rebuilt the two modules and root. The exact `lake env lean -j1 AxiomAudit.lean` results for **424** declarations including 153 under `FrontierResearch.StageTests` were 3 with no axioms, 12 with propext alone, 53 also using Quot.sound and 356 using all three including Classical.choice. No sorryAx. `lake env leanchecker --fresh FrontierResearch` passed.

The new exports `payload_separate` and `payload_controls` use all three axioms. `payload_isolated` and `payload_step` use propext and Quot.sound. These statements cover the indicated typings, conversions and nonconversion. They do not prove auxiliary termination, the interpretation of the fresh copy, the origin of a head or the unrestricted conclusion of [C090](../research/claims/C090.md).

```text
23f763dc94212c0de46e415c53ee0cb7b64f47714617806f99494ddde79c9e6f  formal/FrontierResearch.lean
a0f33d1f078e28e4d808a2e5c2ae17613a48dc5cc12e76258197fe0c24a9872c  formal/AxiomAudit.lean
b5ff6e24bb33740b5a69d5620db778de281ed7f8a92fae1857467780d668ab0f  formal/audit.json
3ba1b28986a0d0fa23b376e90dda1917610172eb47ab85f532228dea1dafaa6e  notes/open-payload.md
be64275c1f42e9bd2cc96b07d0c70d24e63f69fdcdfb07c7637f4dba1b6d1028  formal/FrontierResearch/OpenPayload/Controls.lean
a2f6d909caad22deb202c3006873d2eb8bda445af4900a4154799a0338e18d39  formal/FrontierResearch/OpenPayload/Relay.lean
```

### Later observations and substitution

14 December 2026 · [#94 correction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bb53cbcf3138a9c5897f944052b3cd1b8ac4b53a) · [#96](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/96#issuecomment-7689901852) · [#97](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/97#issuecomment-7689902411) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/37974f3a33d69586c4461796ab3b64dc8bf4dba3) · [Readings](../reviews/recursive-call.md#later-observations-and-substitution) · [Main and CI](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64)

I compared all five digests at receipt, then edited the notes to address the review and link the integrated proofs. The earlier digests above refer to those earlier versions. The index, supporting arguments and review distinguish the open term checked in Lean from its use in the ordinary proofs. No article or approved question changed.

PASS in the clean verification clone advanced from [c596a45](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c596a458d9c5713258644118a7b73328ea5831c8) using Lean 4.33.1 and one thread. Three modules and four prospective exports passed focused checks. From `formal/`, `lake build +FrontierResearch` rebuilt the new modules and root. `lake env lean -j1 AxiomAudit.lean` matched **428** exact entries, 157 in the stage tests. Three use no axioms, 12 use only propext, 53 add Quot.sound, and 360 also use Classical.choice. No sorryAx. `lake env leanchecker --fresh FrontierResearch` passed.

The four exports `reply_substitution`, `substituted_miss`, `reply_inputs`, `reply_controls` use all three. The simultaneous substitution proof separates a type binder from a term binder. An initial elaboration failed because of two meanings of holds and different unfolded forms of the predicate. The fix uses the qualified imports and explicit predicate changes seen in the checked modules. None of these exports asserts the identity obstruction for an auxiliary syntax or proves admission for every constructor.

```text
09183abacae4a6e02e2f7aaa2545788702bf7eca1db55a4668622d490fc115c3  formal/FrontierResearch.lean
255ca27eca5a1c3725e83412363ff77a2727a40f57bcc94b8b28417a3c5566d5  formal/AxiomAudit.lean
085dd0b318ad6aba6349fe0f904f85faf02112205d3fcfa7daf0aa9df8ab85d0  formal/audit.json
ba05a43c9adc6d1d87a5f6eeeab46eae93e637caa661e5ee67830830cde1ff91  notes/open-payload.md
44dfb222ec7895ee303d640f9f90c7f63e97f73eac6baddaf0671d3658e7e6ed  notes/late-observation.md
4d035a3540d75f7b09475011ce39c70b863f41cb0862c4da78b3fba1a40ae062  notes/substituted-reply.md
c6f2cc49ea7395eb328f0f26cd11baca03b5349d58982ec790af0ac536069cd8  formal/FrontierResearch/SubstitutedReply/Controls.lean
d76531d668b98ae389a93eda9537c5e319f0893a4deae0cfab923ae421feaefe  formal/FrontierResearch/SubstitutedReply/Handler.lean
25b89dfbc50f5b9a4d508a8db6643f7a450b0ac4763a74591acada8631e653b3  formal/FrontierResearch/SubstitutedReply/Substitution.lean
```

### The paired range test

14 December 2026 · [Released sources](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/99#issuecomment-7690401959) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/af29c43376d5c4eb41e804f10489245a7aecb60c) · [C093](../research/claims/C093.md) · [C094](../research/claims/C094.md) · [Adversarial reading](../reviews/recursive-call.md#the-paired-range-test)

On a clean verification checkout of the combined proof, Lean 4.33.1 on arm64 macOS, one thread, `lake build +FrontierResearch` passed using the existing checked dependencies. `lake env lean -j1 AxiomAudit.lean` and the exact comparison with audit.json matched **430** entries, including 159 stage tests. Three use no axioms, 12 use only propext, 53 add Quot.sound and 362 also use Classical.choice. No sorryAx. `lake env leanchecker --fresh FrontierResearch` passed.

The two new exports `paired_miss` and `paired_contexts` use all three axioms. The initial check resolved unqualified K and L to unrelated definitions. The final declarations use Joint.K and Joint.L. They give a lower inequality for the listed slots and two controls. In each control W occurs in the input. Only in the later position can a variable return W at the marked handler type. No Lean theorem here derives the slot conditions from all constructors, interprets pairs at every type, or proves the auxiliary reduction terminates. The [carrier theorem](../notes/paired-range.md) relies on ordinary arguments for these steps.

```text
dc46a08f13a9529eafb6bc9249fd7c8d7ceeeceb009a98c3c68f77136ab084ad  formal/FrontierResearch.lean
c6c4628d417e5507e6299610873e7123a48a278a76c314743114cb916d330362  formal/AxiomAudit.lean
bb97039a05365f667f2b1b6bf0a3a9fbf3c2fc1ac13d1440a53c310b9e9a9a1b  formal/audit.json
7c39734764ce0425a037c29ddeb8a71e5d96b0a8fe245bc3420f147887eecab4  formal/FrontierResearch/PairedRange/Controls.lean
d946133a8127ecf1928b4d70a8c38b6e084b13fca060bf5c5ed5678b856d6a45  formal/FrontierResearch/PairedRange/Slots.lean
e1e95421f42ba0704c786ea92afdff8a98861afb25d0c8a6707f54b251e7c24d  notes/paired-range.md
```

### From membership to failure of the law

14 December 2026 · [Release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/100#issuecomment-7690828801) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b5e9c559fea534cde7c93af05c8e451081d7d8e0) · [C095](../research/claims/C095.md) and [C096](../research/claims/C096.md) · [Review](../reviews/recursive-call.md#from-membership-to-failure-of-the-law)

The clean verification clone advanced from [af29c43](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/af29c43376d5c4eb41e804f10489245a7aecb60c) by fast-forward. Lean 4.33.1 arm64 macOS, one thread. `lake build +FrontierResearch` built the six new modules and root using checked dependencies. `lake env lean -j1 AxiomAudit.lean` and exact comparison with audit.json passed all 435 declarations, including 164 stage tests. Three use no axioms, 12 use propext, 57 use propext and Quot.sound, and 363 also use Classical.choice. No sorryAx. `lake env leanchecker --fresh FrontierResearch` passed.

The public `paired_law` uses all three axioms. The four controls `paired_inhabited`, `paired_outside`, `paired_free` and `paired_mixed` use propext and Quot.sound. The [iterator theorem](../formal/FrontierResearch/PairLaw/Range.lean) is checked by the build and fresh replay. A separate `#print axioms` check in the same clone on the six declarations in F17.Layered.PairLaw reported propext and Quot.sound for `atK`, `readyAt`, `allowed` and `reader`. Both `typing` and `criterion` also use Classical.choice. These six are separate from the 435 public audits. Focused checks first failed with a redundant bottom rewrite, an unresolved row inequality, malformed existential binders and ambiguous K and lam. The final files simplify both bottom coordinates together, use the given bound directly and qualify the type and term constructors.

The earlier digest for the ordinary proof refers to [4e062ea](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4e062eaeb9b66f8dd40059a0334a957d9d4c0efb). Only its final paragraph on Lean coverage changed. The new proof does not establish the last [membership premise](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/101).

```text
a3bdfd5e9caf725dd2e042ffa189bcac72666904ddb779e26b71492a42c72f8b  formal/FrontierResearch.lean
fa0412b91f639e2c5103da5c03ab4965b0d617d3e970a899c681cebef3b8b508  formal/AxiomAudit.lean
259080cb0607aa10c5f6a62d7186016cab01e8824d3d03afafd89b2b44361772  formal/audit.json
f919ec3168932152f70e3fa12734708497e084cb9c5ec0f76be6a339eb6329c5  notes/paired-law.md
2e46cb24226e550825435f0c102da42799555d02f0c8aa94d2ab9368949ee06f  formal/FrontierResearch/PairLaw/Control.lean
9302ed47a32bfe88b5affd214ec044b4ff9a0f3b01efc5961ef393d1265c3dfb  formal/FrontierResearch/PairLaw/Criterion.lean
d88280731ae6f2b00d8253e9b1215aaaab0c2701534d5066e4429d42967f867b  formal/FrontierResearch/PairLaw/Policy.lean
26a5e5dfb9bda3bbbb382d7cda65f2ecadbad42361af024040529c9caca8641a  formal/FrontierResearch/PairLaw/Range.lean
593ac4d4972694a61f48714a4d18b1f5351b27fc0c7988611e46f00d64a02e88  formal/FrontierResearch/PairLaw/Relation.lean
79ada99b0952145522bff10576addb5d4886c238ad4c3c99419aefea24cd3573  formal/FrontierResearch/PairLaw/Typing.lean
fa2a38fcc0a94e748a2d25267959bd461dbd6419024ac69acece9f16797e1ff4  notes/paired-range.md
```

### The filtered interpretation

14 December 2026 · [Lean release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/101#issuecomment-7691130493) · [Combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/475ff163c1ec5eb319f2ed9c6dd3db903482c924) · [C097](../research/claims/C097.md) · [Independent readings](../reviews/recursive-call.md#the-filtered-interpretation)

The clean local verification checkout moved by fast-forward from [b5e9c55](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b5e9c559fea534cde7c93af05c8e451081d7d8e0) to the combined proof. On Lean 4.33.1, arm64 macOS, one thread, `lake build +FrontierResearch` built the six new modules and root over checked dependencies. `lake env lean -j1 AxiomAudit.lean` and the exact comparison with audit.json matched all 439 declarations, 168 in StageTests. Three use no axioms, 12 only propext, 57 propext and Quot.sound, and 367 also Classical.choice. No sorryAx. `lake env leanchecker --fresh FrontierResearch` passed.

The four new exports `joint_membership`, `joint_exclusion`, `joint_examples`, `joint_trial` use all three. The first two statements are unconditional apart from closed typing. The third checks the original input recovery and iterator laws for the same constructor. The last accepts the trial in the second relation while rejecting it in the first with every possible lower partner. An initial elaboration failed because the result type Binary did not determine the parameters of pred. The final definition annotates them explicitly.

```text
9a921869c26a213b72a92707ea26a2dcf81abca3257fdfb5afc9798aa618249e  formal/FrontierResearch.lean
83adff40b274867c647e63afe3605241cab82d3cebaa627f61ebde2edc3d3ceb  formal/AxiomAudit.lean
615dcf05fb31e2418bf0be723d861776e6908818fae6eb750be785b1ffd4f3ec  formal/audit.json
8529580245a3698b444447eee9a30531b3959a3007ba19f815a6b8df40ad6d03  notes/filtered-pairs.md
1c8c742b8abf9de74e209a81d2e0684c3484a9b360a7db227688e051d6e2299b  formal/FrontierResearch/FilteredPairs/Admission.lean
8df53724e2fed30944a26c9e36cb09334fc1a1b8b23f105b0e0ac74bcc9d22f3  formal/FrontierResearch/FilteredPairs/Lift.lean
7fc30ac57a23b4f6e21b720ea2a6d8e22e9d93615900bee07712a68256fbce43  formal/FrontierResearch/FilteredPairs/Policy.lean
917cbb5f0796603fea6265e30927b33cbbb7ccb371875dacb69e420817b2c54d  formal/FrontierResearch/FilteredPairs/Relation.lean
66716f94430408f6d6380c388bc0bca6217273982aec7f6de1cc167cbe8eb2c8  formal/FrontierResearch/FilteredPairs/Transfer.lean
5bc1755043a1759d0ef5595cb51aeceb3130b3a01687ff7a375c0af0aa4adb73  formal/FrontierResearch/FilteredPairs/Typing.lean
```


[Paper release](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/102#issuecomment-7691611465) at [f30b57c](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f30b57c9b210a87c1ebb61af771421c22a2fb432) · [Seven pages](../output/pdf/joint-carrier.pdf) · [Standalone source](../paper/joint-carrier.tex). SHA-256 follows.

```text
47ad993a19c2a60c4d106bc7a45535bbbae2267e78bae2f98cca54a2e55aa173  paper/joint-carrier.tex
badc1f574f9336d96b193e49e0649ea5ae2875fb616f85d9f0ea9d27bfce6c7e  output/pdf/joint-carrier.pdf
```

Two separate empty directories each received just the source. With Tectonic 0.17.0 the following produced identical 81,076-byte files. The build had no layout or reference warnings. I rendered all pages with Poppler and checked text, equations, references and margins. I also rebuilt all three articles from a clean archive of [f30b57c](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f30b57c9b210a87c1ebb61af771421c22a2fb432) with [the documented epochs](../README.md#build-the-working-paper). The outputs matched all three tracked PDFs, including the 90-page scoreboard copy and six-page retractions article.

```sh
SOURCE_DATE_EPOCH=1797206400 RAYON_NUM_THREADS=1 tectonic -Z deterministic-mode joint-carrier.tex
```

All 17 named Lean links in the new article resolve to declarations in the target modules. The root theorem and audit links also resolve. Of the 25 URI annotations, 21 point into this repository. The original statement, LICS record and arXiv page returned HTTP 200. The ICFP DOI resolved to ACM, which returned HTTP 403. Crossref confirmed the citation. The [source comparison](../sources/icfp99.md) links the separate text used for page checks. This check makes no priority claim. The earlier hashes for paired-range.md and paired-law.md refer to the versions at [e48e220](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e48e22072542b7e06479eab90d083320b5fa3568) before status updates and forward links.

The [integration issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records the public main revision, clean reproduction receipt, remote checks, link counts and any remaining limits.
