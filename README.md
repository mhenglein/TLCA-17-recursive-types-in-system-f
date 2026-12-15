# TLCA 17 · Recursive types in System F

**Can System F define Mendler’s recursive types by βη conversion?** Our [argument for review](notes/direct-word-proof.md) gives a negative answer under the [fragment-preserving interpretation](sources/word-transfer.md). It uses one positive body, `Z(X) = ∀A.(X → A) → A`. The recursor would have to recover every input of type `Z(S)` through some finite type `S`, including a free variable.

**What changed.** A finite word attached to a type cannot decrease under this recovery. Yet `Z(S)` extends the greatest word of `S` by one letter. For `I = ∀X.X → X`, the greatest word is `[1]` and `Z(I)` admits `[1,1]`. The [direct stack proof](notes/direct-word-proof.md#4-recording-a-pass) handles copied arguments. The [Lean test](experiments/trace-replay-117/standalone/Printed.md) now derives the comparison from the two typings and open βη conversion. [Exact claim](research/claims/C154.md) · [Review](reviews/word-transfer.md) · [Verification](results/word-transfer.md)

[Urzyczyn’s question](https://tlca.di.unito.it/opltlca/problem17.pdf) distinguishes Geuvers and Spławski’s inductive encoding from [Mendler’s 1987 recursor](sources/mendler.md). [Spławski and Urzyczyn](sources/icfp99.md) proved the β-only fold and unfold obstruction. Their βη question needs another argument. The two arrow domains in Z imply positivity. The stricter reader `∀B.B → X` admits [input recovery](research/claims/C048.md). Its full recursion law across arbitrary carriers remains open here.

## Check the direct proof

With Python 3.12 and Lean 4.33.1 including `leanchecker`, run this from the repository root.

```sh
python3.12 -B experiments/trace-replay-117/standalone/assemble.py
```

[Standalone sources and instructions](experiments/trace-replay-117/standalone/README.md) · [Finite contexts](experiments/trace-replay-117/standalone/OpenTarget.md) · [Axiom audit](experiments/trace-replay-117/standalone/axioms.txt) · [Discussion](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117)

**Status.** The [current proof](notes/direct-word-proof.md) is a research note under review. The [earlier conditional draft](experiments/trace-replay-117/paper/TLCA17.pdf) predates the direct proof. The [publication restriction has been lifted](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107#issuecomment-7749023409).

## Earlier results and papers

| Working paper | Reading copy | Editable source |
| --- | --- | --- |
| One test for Mendler recursion in System F | [PDF](output/pdf/one-test.pdf) | [LaTeX](paper/one-test.tex) |
| Mutual retractions without isomorphism in System F | [PDF](output/pdf/open-retractions.pdf) | [LaTeX](paper/open-retractions.tex) |
| Input recovery and iteration without Mendler recursion | [PDF](output/pdf/joint-carrier.pdf) | [LaTeX](paper/joint-carrier.tex) |

[Build commands](#build-the-working-paper) · [Source question](research/problem.md) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Earlier results](docs/results.md)

<details>
<summary>Earlier results, scope at each checkpoint and proof links</summary>

[One positive body excludes all retracts of finite package towers over M](research/claims/C151.md). [One finite type passes every depth test](research/claims/C152.md). [One typed pair carries the tests at all depths](research/claims/C153.md), yet no closed decoder can recover an arbitrary input from this constructor.

[The package over the Mendler iterator supports H iteration but cannot recover its input](research/claims/C150.md). This holds for every choice of encoder and decoder. The [twelve studies](research/approaches/A150.md) include a [combined Lean check](results/rigid/check.sh).

[One variable occurrence must detect every failing stream](research/claims/C131.md) under the stated split hypothesis. A [separate obstruction](notes/earlier-choice.md) rules out every closed typed map in the child test for the two boxed iterators M and J.

[One binder must distinguish a whole set of selected traces from every single deletion](research/claims/C129.md). This strengthens the [whole-value test](research/claims/C128.md) for an open H split. It leaves the general representation question open.

[A necessary condition for G](research/claims/C127.md) excludes both Joint.N and Binary.N and a larger family of carriers. The proof needs a binder whose behavior can isolate one choice among unboundedly many options. The [nested choice](research/claims/C125.md) and [empty path](research/claims/C126.md) results give related exclusions for F. Other representations remain open.

**[Input recovery and iteration without Mendler recursion (PDF)](output/pdf/joint-carrier.pdf)** · [Editable LaTeX](paper/joint-carrier.tex) · [Lean proof](formal/FrontierResearch/FilteredPairs/Admission.lean) · [Review](reviews/recursive-call.md#the-filtered-interpretation) · [Reproduce](#check-the-result)

[One token](research/claims/C117.md) carries every type test in a multiset interpretation. For a split of H, sufficiently deep iteration [forces two branches to share an observation](research/claims/C118.md). The continuation example allows sharing, so this leaves the general problem open.

[One proposed intermediate address fails](research/claims/C121.md) the trace test. Under a freshness condition, the address must preserve the entire set of earlier costs. Two alternatives pass the tests separately. Neither gives a program.

**[The Church carrier fails for H](research/claims/C124.md).** Lean rules out every encoder and decoder pair on this carrier for the open split law. The proof also gives a necessary condition on arbitrary carriers. Other representations remain possible.

**Interim results · 14 December 2026.** [C111](research/claims/C111.md) rules out all encoder and decoder pairs for H on the specific package of C110. [C112](research/claims/C112.md) shows that any proposed split must send tests arbitrarily far back through a stack. The weaker path condition alone cannot rule out a split. [Two decoders for one encoder](research/claims/C114.md) give different answers in the [linked test](research/claims/C113.md). The types differ in this example, leaving the required equal-type case open. [C115](research/claims/C115.md) shows that all admissible replacements force loss at matching types, while one replacement restores both unequal-type examples. The [boxed-constructor proof](supplements/proof.md) treats a weaker open equation. Other representations remain possible.

For the reader P(X) = ∀Z.Z→X proposed by [Régnier and Urzyczyn](https://arxiv.org/abs/cs/0212005), one type supports both input recovery and iteration with the same constructor. **Lean now rules out full recursion for every constructor on that type.** [The exact statement](research/claims/C097.md) leaves other types open. The [proof map](notes/filtered-pairs.md) explains why testing one input twice works.

**[No fixed depth of alternating universal binders suffices for every positive body.](research/claims/C108.md)** For each depth we give a body requiring that many binders along one path of its carrier. [Lean checks the reduction](formal/FrontierResearch/PredicateChoices/Diagonal.lean) and an [ordinary proof](notes/predicate-choices.md#from-the-diagonal-to-a-syntax-bound) gives the depth bound. Whether one body excludes every finite carrier remains open.

For a [positive body H](research/claims/C103.md), any representation must contain two kinds of universal binder. At each, some argument must use the bound variable positively and go beyond arrows on that variable alone. The [Lean proof](formal/FrontierResearch/StagedRequests/Controls.lean) allows arbitrary closed types. [Both recovery and iteration examples](notes/staged-requests.md#controls-and-boundary) still pass these necessary tests.

The [first map in the full rule](research/claims/C106.md) distinguishes hidden choices that every reader can miss. The stronger test at H covers a whole iterator step as a supplied argument. Both examples have [an extra field that defeats this comparison](notes/hidden-choices.md#the-next-obstacle-occurs-on-the-actual-fields).

At [any proposed representation](research/claims/C099.md), full recursion for this reader requires a permitted predicate inside the carrier that contains every child in a countable sequence and omits their parent. The [Lean proof](formal/FrontierResearch/ArbitraryCarrier/Countable.lean) also shows what iteration alone requires. [Both examples](notes/arbitrary-carrier.md#actual-controls-and-a-failed-converse) separate the tests.

The proposed retraction test has a positive answer. Two closed constructions disprove the implication from mutual polymorphic retractions to isomorphism. [Short paper (PDF)](output/pdf/open-retractions.pdf) · [LaTeX](paper/open-retractions.tex) · [Review](reviews/retractions.md) · [Checks](results/retractions.md)

[Detailed working paper (PDF)](output/pdf/one-test.pdf) · [LaTeX](paper/one-test.tex) · [Lean declarations](formal/FrontierResearch.lean) · [Lean guide](formal/README.md)

**[The same recursive call works at every selected child](notes/selected-calls.md).** For P(X) = ∀Z.Z→X, the step may choose any polymorphic selector u and get the recursive answer at u[T] p. [Lean verifies](formal/FrontierResearch/SelectedCalls/Law.lean) that the same constructor fails the unrestricted rule. [Exact statement](research/claims/C083.md).

**[All selected answers still miss a fresh answer](notes/selected-answers.md).** At any carrier, a program given only these answers about an arbitrary h cannot recover h x for a fresh child x. [Lean proof](formal/FrontierResearch/SelectedAnswers/Recovery.lean) · [Scope](research/claims/C084.md). Even [the actual recursive answer](notes/actual-answers.md) cannot be recovered this way if the step is hidden. [Conditional theorem](research/claims/C085.md) · [Lean proof](formal/FrontierResearch/ActualAnswers/Actual.lean).

**[How much of the step is enough?](notes/restricted-step.md)** A program can use the step repeatedly, at any type. With [only a forward map](formal/FrontierResearch/RestrictedStep/Head.lean) in the specified interface it cannot reproduce the open rule. Adding [a reverse map](formal/FrontierResearch/RestrictedStep/Reverse.lean) recovers the entire step. [Exact scope](research/claims/C086.md).

## What changed

- [The earlier ordinary proof](notes/paired-range.md) tests a reader on its actual inputs. [Its scope](research/claims/C094.md) is unchanged. [The conditional Lean proof](formal/FrontierResearch/PairLaw/Criterion.lean) isolates [one membership judgment](notes/paired-law.md). [The new proof](formal/FrontierResearch/FilteredPairs/Transfer.lean) closes it without auxiliary reductions. [First test](formal/FrontierResearch/PairedRange/Slots.lean) · [Its limits](research/claims/C093.md) · [Iterator test](research/claims/C096.md)

- [Lean now rules out copying a fresh handler](formal/FrontierResearch/SubstitutedReply/Handler.lean) after substituting open arguments in a reply. [The control](formal/FrontierResearch/SubstitutedReply/Controls.lean) shows why one type must be fixed earlier. [The proof](notes/substituted-reply.md) extends an [ordinary exclusion for later observations](notes/late-observation.md) to more constructors. [Exact scope](research/claims/C092.md).

- [The original payload and the actual call](notes/open-payload.md) can each be recovered separately. At the joint constructor no program gives both to a free step when the payload itself receives the recursive function. [C090](research/claims/C090.md) is an ordinary proof. Lean checks the [map comparison](formal/FrontierResearch/OpenPayload/Relay.lean) and [controls](formal/FrontierResearch/OpenPayload/Controls.lean).

- Two ordinary proofs test [a function given the same variable in both positions](notes/diagonal-argument.md) and [the actual iterator applied to the decoded input](notes/decoder-argument.md). The first takes a fresh function. The second concerns one form of program at the joint constructor. [Exact limits](research/claims/C089.md). Neither proof is in Lean.
- [The payload can take the function itself](notes/delayed-input.md). Even with the full step, selected answers cannot replace a fresh function h in g[T] id h p. [Lean proof](formal/FrontierResearch/DelayedInput/Step.lean) · [Scope](research/claims/C087.md). The actual recursive call can depend on g.

- [One test rules out finite combinations of whole child calls](notes/combined-calls.md) in a specified constructor field, under [two restrictions](research/claims/C081.md). [Lean proof](formal/FrontierResearch/CombinedCalls/Admission.lean). [One closed term](notes/literal-test.md) explains a limit of this method. [Scope](research/claims/C082.md) · [Lean proof](formal/FrontierResearch/LiteralTest/Equivalence.lean).
- The earlier [result for every reply m in a (n[D] m)](notes/all-predicates.md) includes replies that reuse the outer handler. [Exact statement](research/claims/C080.md) · [Lean proof](formal/FrontierResearch/AllPredicates/Exclusion.lean) · [Proof with one observation](formal/FrontierResearch/AllPredicates/Single.lean).
- [Régnier and Urzyczyn](https://arxiv.org/pdf/cs/0212005#page=3) proposed testing P(X) = ∀B.B→X. We can store an arbitrary P(T) in a finite T and recover the original open variable. [The two types cannot be isomorphic](research/claims/C047.md). The examples refute Conjectures 1.1, 5.4 and 5.5 under [their definitions](sources/retractions.md).
- [Open case analysis](research/claims/C046.md) returns the predecessor itself. A [Boolean reader](research/claims/C048.md) gives [one pairing operation](research/claims/C049.md) at every depth. Even the version with a map to the empty type fails the full recursion law.
- [A later construction](notes/shared-iteration.md) supports open pairing and iteration with one constructor. Its [stages](formal/FrontierResearch/SharedIteration/Towers.lean) have no common admissible bound in the tested models. [Two probes](notes/iterator-probes.md) rule out **every recursor for this constructor**. Other constructors remain open. [Lean proof](formal/FrontierResearch/SharedIteration/Probes.lean) · [Checks](results/recursive-call.md).
- For P, [three probes](notes/quantified-probes.md) exclude both the joint constructor and a variant that can consult the child at two types. Both still recover the input and iterate. [Lean proof](formal/FrontierResearch/SharedIteration/Quantified.lean).
- [One fixed constructor](notes/open-queries.md) escapes every list of the original tests. [Two probes that call their handler](notes/handler-probes.md) still rule out full recursion for that constructor and any depth of the specified nested requests. [Lean proof](formal/FrontierResearch/HandlerProbes/Exclusion.lean).
- [A handler that uses the package](notes/live-package.md) escapes the pulse and handler tests, including mixtures of samples detected by `inspect`. [Lean proof](formal/FrontierResearch/LivePackage/Samples.lean).
- [A different argument](notes/fresh-field.md) tracks where each type comes from. [Lean rules out an infinite sequence of open calls](formal/FrontierResearch/FreshField/Calls.lean) at a modified input. Deriving that sequence from the equation remains an ordinary argument.
- **[Lean now rules out every full recursor for the same live constructor](formal/FrontierResearch/Layered/Exclusion.lean).** The [proof](notes/layered.md) tests the actual handler on constant packages and [records the complete recursive call](notes/exact-step.md). It uses the original input. [Exact scope](research/claims/C069.md).
- A [pointwise reply](notes/reply-range.md) defeats [one test](formal/FrontierResearch/ReplyRange/Witness.lean) while keeping recovery and iteration. **[Testing its whole function argument](notes/reply-functions.md) rules out every full recursor for that replacement.** The [Lean proof](formal/FrontierResearch/ReplyFunctions/Examples.lean) covers [two families of replies](research/claims/C072.md) in the same constructor.
- [Direct package calls at any type](notes/reply-growth.md) also fail. One reply defeats every test on constant packages. [A test using all type tags](notes/reply-finite.md) rules it out and covers replies determined by finitely many tags. [Lean proof](formal/FrontierResearch/ReplyFinite/Combined.lean) · [Scope](research/claims/C074.md).
- [One reply escapes three tests](notes/reply-arguments.md) at every choice of the hidden type. Two packages agree on constant maps and differ on the identity. This still rules out full recursion for that constructor. [Lean proof](formal/FrontierResearch/ReplyArguments/Necessary.lean) · [Necessary condition for any reply in this constructor](research/claims/C075.md).
- **[One fresh tag](notes/cofinal.md) rules out every reply in this constructor that avoids the outer handler.** The reply can use the child and input at arbitrary types. [Lean proof](formal/FrontierResearch/Cofinal/Exclusion.lean) · [Exact limit](research/claims/C076.md).
- **[The same six inputs must work across all later choices](notes/fixed-prefix.md)** for each test. This rules out replies that use the handler only inside arguments to calls headed by the input. [Lean proof](formal/FrontierResearch/FixedPrefix/Forced.lean) · [Two examples and scope](research/claims/C077.md).
- **[One choice must now work for every lower handler](notes/paired-probes.md)**, including bottom. The child can be required to return bottom at every legal tag. This rules out [more uses of the handler](research/claims/C078.md) in the fixed constructor. [Lean proof](formal/FrontierResearch/PairedProbes/Forced.lean) · [Worked example](formal/FrontierResearch/PairedProbes/Control.lean).
- **[The child itself can be fixed to bottom](notes/bottom-child.md)** while retaining all earlier choices. This [rules out](research/claims/C079.md) replies where every use of h is inside an argument to the child or input, even at locally bound types. [Lean proof](formal/FrontierResearch/BottomChild/Forced.lean) · [Why the extra test matters](formal/FrontierResearch/BottomChild/Control.lean).
- The step must receive the identity map, the original input **and the same recursive call**. See the [current review](STATE.md#current-review) and [earlier parallel work](reviews/parallel-integration.md).

[Urzyczyn’s 1999 question](research/problem.md) concerns the recursive rule of [Mendler](sources/mendler.md). [Geuvers and Spławski’s inductive encoding](https://tlca.di.unito.it/opltlca/problem17.pdf) and [Spławski and Urzyczyn’s β-only impossibility result for Fold and Unfold](sources/icfp99.md) leave the βη question open. [Theorem 40](output/pdf/one-test.pdf#page=80) excludes a class of carriers with [safe negative binders](research/claims/C031.md) and [selectors of any arity](research/claims/C045.md). [Theorem 41](output/pdf/one-test.pdf#page=82) concerns [one word carrier](research/claims/C044.md) and has [partial Lean coverage](results/direct.md).

[Source question](research/problem.md) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Earlier results](docs/results.md)

</details>

## Check the earlier formal results

From a clean checkout with Lean 4.33.1, Git and Python 3.11 or later, run `LEAN_NUM_THREADS=1 ./formal/check.sh`. It checks the [axiom inventory](formal/audit.json) and replays the proof in the kernel. See the [Lean guide](formal/README.md) and [current verification record](results/recursive-call.md).

Run `python3.12 scripts/check.py --experiments` for the repository checks and four groups of examples with [43](experiments/records/E001.md), [84](experiments/records/E002.md), [63](experiments/records/E003.md) and [190](experiments/records/E004.md) checks.

## Build the working paper

For each paper, run its command with Tectonic 0.17.0 from the repository root.

```sh
export RAYON_NUM_THREADS=1
SOURCE_DATE_EPOCH=1797206400 tectonic -Z deterministic-mode --outdir output/pdf paper/joint-carrier.tex
export SOURCE_DATE_EPOCH=1797120000
tectonic -Z deterministic-mode --outdir output/pdf paper/open-retractions.tex
tectonic -Z deterministic-mode --outdir output/pdf paper/one-test.tex
```

Each LaTeX file includes its own bibliography. For a standalone build, use the filename alone and omit `--outdir output/pdf`. Tectonic may fetch standard packages on first use.

[Citation](CITATION.cff) · [License](LICENSE) · Codex assisted with the research, writing, Lean proofs and internal reviews.
