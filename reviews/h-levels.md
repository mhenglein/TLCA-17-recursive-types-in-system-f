# Review of mixed H levels and the two encoders

14 December 2026 · [Argument](../notes/h-levels.md) · [Checks](../results/h-levels/checks.md) · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106)

## Verdict

The result is a local separation. The [source question](../research/problem.md)
requires all finite representations to be excluded for one source
operator, or a full definition. This proof does neither. It uses the
[open exclusion](../formal/FrontierResearch/IteratorH/Result.lean)
at the single carrier M. For arbitrary closed N the new consequence
is [Experiment.necessary](../formal/FrontierResearch/HLevels/Counter.lean).
The second encoder shows why the converse fails.

I checked the declarations and source interfaces. Two additional
read-only reviews checked the open term construction, the graph
tests, and their quantifiers. These are local checks by agents.
There is no external review or priority claim.

## Open terms

* [Fold](../formal/FrontierResearch/HLevels/Fold.lean) uses C109's
  actual wrap. The recursion argument f returns the whole pair.
  Only its first projection is used when lifting the payload.
  Both equations hold on open terms. The separate typing and raw
  conversion judgments agree with the repository's convention.
* [Levels](../formal/FrontierResearch/HLevels/Levels.lean) uses
  O = ∀Z.Z, H = Relative.T and the action of LayerRecovery.
  Reading B₀ requires type η. The power H⁰ is the identity.
  One reviewer proposed the smaller fold at H(M) alone. Its open
  finite-level equations suffice, but its rebuilding returns E of
  a graph, always nonempty. The pair lets rebuilding fix bottom.
* [Join](../formal/FrontierResearch/HLevels/Join.lean) and
  [Family](../formal/FrontierResearch/HLevels/Family.lean) answer
  the initial concern that individual levels need not give one
  mixed open term. The last O field is held fixed in mappedTwo.
  The projection proof discards it. The forward theorem permits
  any nonempty finite list of typed terms in the same term context
  at type depth zero. Indices are zero based. The fetch programs
  are a family indexed outside System F.
* In noTuple the inputs use one free term variable x : M. The
  consumer is any closed curried term with the listed domains,
  including an empty list. It has no separate access to x. The
  proof inserts rebuilding by [noFactor](../formal/FrontierResearch/HLevels/Boundary.lean)
  and uses the one-variable substitution law at the final step.
  No product η, infinite tuple or bound on term sizes is assumed.

## Graph tests

* [Raw](../formal/FrontierResearch/HLevels/Raw.lean) gives a decoder
  only for the untyped conversion relation. Soundness sends the open
  equation to equality on arbitrary closed graphs. No converse is used.
* [Question](../formal/FrontierResearch/HLevels/Question.lean) fixes
  one graph before choosing N, the decoder or an observed label.
  The initial-arrow count stops at the first universal. In contrast,
  selector widths include all right-hand arrows under universals.
  At width one the next selector still differs from both O and I.
  The two-marker menu lets each outer answer omit one failure at M.
* The recording handler excludes the whole record at a single
  answer. The change of policy is separate for each t. A variable
  used as a type argument may still receive the distinguished
  selector. Agreement handles that case. Literal absence concerns
  only the actual type arguments in the decoder. The new
  [context theorem](../formal/FrontierResearch/HLevels/Result.lean)
  addresses a review question about open terms. It requires valid
  assignments that pass this same policy. Arbitrary extra values
  need not pass it. The graph q has no closed typed representative
  at H(N). It is an assignment to the open variable.
* [Mixed](../formal/FrontierResearch/HLevels/Mixed.lean) admits
  nonempty directed unions. All closed arguments to a first map
  must give trees. The second map of the graph request is bottom.
  The predicate comparison retains the explicit policy and legal
  tag hypotheses of C100. [Limit](../formal/FrontierResearch/HLevels/Limit.lean)
  uses finite supports to take unions. [Membership](../formal/FrontierResearch/HLevels/Membership.lean)
  separates recovery from passing at M using the predicate of finite
  approximants. That predicate is a legal choice under full. It need
  not be closed under limits. Neither the loop nor its approximants
  are claimed as closed programs.

## Falsification at the same M

A reviewer initially read δ as taking a step of type RAlg. Checking
the [exact type](../formal/FrontierResearch/LimitChoices/Iteration.lean)
resolved this. The outer step has f : X→A and z : H(X). The inner
handler has three arguments. [Control](../formal/FrontierResearch/HLevels/Control.lean)
checks δ : M→O and δ(B₀ y) = y. It proves that H(O) embeds into
H(M) and H(O) embeds into M. The two composites between H(M) and M
are projections. In particular the equations E′ D′ E′ = E′ and
D′ E′ D′ = D′ do not give D′ E′ = id.

[Action](../formal/FrontierResearch/HLevels/Action.lean) checks the
first map even when the hidden label varies with the answer.
At bottom the original first map returns bottom while the other
returns a wrapped value. The recording handler sees this difference.
[Collision](../formal/FrontierResearch/HLevels/Collision.lean) checks
the two graph memberships and equality of the encoder outputs
directly. No step assumes the split whose absence is being tested.
For every legal t of positive width the changed selector is wider
than any literal in E′, D′ and Q₁. This explains why there are no
finite exceptions in comparison.
