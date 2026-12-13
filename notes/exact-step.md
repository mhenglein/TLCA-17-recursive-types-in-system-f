# Recording the whole open step

13 December 2026 · 17-AV · [Issue 75](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/75) · Base [2d3185f](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2d3185fbc9797bca857b43064a431b1331722f3f)

## Proof outline

For a closed carrier N, assume a typed recursor and the [open conversion](../formal/FrontierResearch/Algebra/Law.lean). Under a structural candidate policy admitting actual substitutions, does a passing constructor output require a strictly smaller predicate at N? The constructor and input can initially be arbitrary. Use the actual typed term for any application to the original problem.

1. In the structural model use a step that returns a nested pair of its tag, first map, recursive map and input. Prove the step is closed and preserves all finite observations. Decode the four projections. No test of equality occurs in this step.
2. Give the result variable the predicate excluding exactly the recorded answers for a chosen family of inputs. Prove bottom belongs and explicitly require the policy to allow the predicate. No continuity is required of a predicate.
3. If a constructor output for one chosen input passes N, the actual equation says the step cannot pass. A failed test exhibits an allowed predicate at N. Project all arguments to recover the identity, the very same recursive function and an input in the family. The new predicate must stay inside N, admit the input at the step body and omit every constructor output from the family.
4. Test singleton and arbitrary families separately. Try policies allowing as alternatives to the constructor output any member of an unbounded set of rejected samples. Distinguish this from the earlier [finite observation criterion](../formal/FrontierResearch/Joins/Criterion.lean). For [the live package](live-package.md), test whether admission follows or a semantic consumer defeats it.

A test that silently changes the answer candidate, assumes the constructor output passes, or computes a discontinuous equality inside the step would be invalid. The [ordinary simulation](fresh-field.md) is independent. Even success for the fixed constructor would leave the quantifier over all representations.

## Result

The argument works for arbitrary families of inputs. It is a necessary condition. It does not assume the finite observation hypothesis in #70 or the history simulation in #74.

Use the [structural model](../formal/FrontierResearch/Diagonal/Sound.lean). A value is a set of tokens. In an arrow test the argument and function are both such values. Application reads a finite list of demands. In particular we do not try to encode every set-theoretic function from values to values.

Fix a closed type N. Suppose R has type `Interaction.recursion N F` and satisfies the open law for C. Take a policy W that [accepts actual substitutions](../formal/FrontierResearch/ProperSubtree/Policy.lean) and allows every result predicate at the alternate tag O = other N. Let S be any set of inputs. Suppose some closed value p in S gives C p passing at N. Here and below the model interprets the terms under the fixed base assignment.

**Conclusion.** There are a closed value v in S and an allowed predicate Q at N such that

1. every closed value in Q passes at N,
2. v passes F with X assigned Q and Y assigned the result predicate below, and
3. Q contains no C z for any closed z in S.

The hypothesis mentions just one p. The chosen v could differ from p. For a singleton it is exactly p. There is also a stronger condition on all the values omitted by Q.

### Proof

Let the step g send t,j,u,p to the pair of pairs ((t,j),(u,p)). Each pair is the [existing encoding](../formal/FrontierResearch/Halving/Pack.lean) using two disjoint observations. Projection at 1 and 2 recovers each slot exactly. Combining the finite sets of demands shows that g is an available closed value. Put r = R[O] g. By soundness of the open conversion, for every closed p we have

    r (C p) = ((code N, id), (r, p)).

Call this recorded value E(p). Its first projection gives the structural code of N, so it differs from bottom. Let the result predicate Y contain precisely the values different from E(z) for every z in S. This is a legal predicate because it contains bottom. The complement is a condition in the proof. It need not be computed by g.

If g passed at the step type, typing R and using the given C p would give r (C p) in Y. The displayed equation rules that out. Unfold the failing universal and arrow tests. They supply a tag, an allowed predicate Q there and three passing arguments j,u,v whose recorded result equals E(z) for some z in S. By projection and separation of structural codes the tag is N, j is the identity, u is r and v is z. The map j gives 1. The last argument gives 2. The map u sends every closed member of Q into Y. Thus Q omits even a closed x satisfying r x = E(z) for any z in S. Applying the equation once more proves 3.

[Record.lean](../formal/FrontierResearch/ExactStep/Record.lean) checks the pair projections, closed step and equation. [Cut.lean](../formal/FrontierResearch/ExactStep/Cut.lean) gives `extract` with just the two required typing and policy hypotheses, and `family` under the substitution assumption. Only R needs syntactic typing here. The open conversion is required separately. Neither proof assumes a well-typed path of intermediate raw terms.

### Samples and controls

At bottom take S={⊥} and w=C ⊥. Require a predicate at N to contain w or some member of a chosen family B of closed values that all fail the N test under this policy. Leave other tags unrestricted. For rigid N, if w passes then every compound instance at N is literally N and its interpretation contains w. Variables already obey the policy. Thus actual substitutions are admitted. The conclusion would give a predicate at N containing neither w nor any member of B. Hence w must fail.

[Samples.lean](../formal/FrontierResearch/ExactStep/Samples.lean) checks this argument without a finiteness restriction. For N = ∀A.J(A)→A it also checks the family of pulses at **all** closed types different from N. At its own type each pulse signals with a bottom handler. A passing value must give bottom there. As a control, the greatest value passes every old finite list of pulse tests and differs from the identity on bottom. Thus those successes do not give exact recovery of the map.

An alternative sample family must still admit the actual constructor output to refute its recursion law. The [finite failures](live-package.md) give no such admission, and the infinite family theorem alone supplies none. The next test is to observe a child only at a fresh type whose handlers cannot be recovered through the earlier result type.
