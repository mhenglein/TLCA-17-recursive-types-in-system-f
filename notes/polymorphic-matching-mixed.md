# Increasing unions for mixed result variables

13 December 2026. [Issue 66](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/66).
Base 448508ad5d1e97ae40877a74dfa8bb2cc940e902.
The [previous argument](polymorphic-matching.md#full-recursion-rules-out-positive-occurrences-of-the-final-variable)
admitted arbitrary countable unions by shrinking the final variable's
candidate to bottom alone. Instead keep finitely many values chosen
by the actual arguments, prove closure for increasing sequences only,
and test the limit against the reader from #62.

## Statement and example

For T = ∀A.D₁→...→Dₘ→A, require each Dᵢ to satisfy Keeps below.
Allow zero arguments. Then neither F X = Bool→X nor F X = ∀Z.Z→X
admits closed c,r of the following types with the open equation.

    c : F T → T
    r : ∀Y.(∀X.(X→T)→(X→Y)→F X→Y)→T→Y
    r[Y] g (c p) =βη g[T] id_T (r[Y] g) p

Use explicit System F with fresh Y,g,p, both kinds of β and η,
and no restrictions on instances. This is a sufficient exclusion
criterion. [Mixed.lean](../formal/FrontierResearch/PolymorphicMatching/Mixed.lean)
proves boolean and quantified for every Line. Here is a closed example.

    S = ∀Z.∀X.(∀Y.(Y→Y)→X)→Z
    T = ∀A.(S→A)→(S→A)→A

The final A is positive at the result and negative in each S→A slot.
The Y binder is negative and unsafe because of its Y→Y domain.
Theorems line and outside check the criterion and failure of both
the previous quiet test and C045 safety. Repeating a slot any positive
number of times gives infinitely many examples.

Both program types are inhabited. For O = ∀Z.Z and I = ∀Z.Z→Z,
a map e:S→O sends s to s[O][I] applied to ΛY.λf:Y→Y.id, where
id:I is polymorphic identity. Thus t[O] e e gives O, which eliminates
into any Y. The recursor type can ignore g, and c may evaluate at
true (at Bool,true for the quantified reader). This typing control is
ordinary reasoning and does not satisfy the equation.

## Why finite refinement works

Use the unary Tags interpretation with all tag indices allowed. Tag
zero is bottom, every other tag is top, the set of all tokens.
This is a different choice from the previous private tags. The
fundamental lemma allows it. We do not transfer arbitrary negative
domains from one choice of tags to another. A candidate is any
predicate on token sets containing bottom. Values supplied to arrow
tests must also be closed under entailment.

For a fixed assignment to the other variables, candidate C for A and
closed argument x passing D at C, **Keeps** asks for a finite list
L of members of C. For every candidate C' contained in C and retaining
L, x must still pass D at C'. The list may depend on C and x.
This is a semantic condition. The following syntax gives checked cases.

* If A occurs only negatively in D, variance allows the empty list.
* If D = S→A and the only closed value passing S at any assignment
  is bottom, retain x applied to bottom. This value belongs to C.
  This case handles the negative occurrences of A in T.
* For S = ∀Z.∀X.H→Z with H ending at X, choose the bottom-only
  candidate for Z and the total candidate for X. Use top for both
  tags. Top passes H since every application of top is top and the
  result test is total. Any closed s passing S therefore gives bottom
  after three applications to top. A closed value returning bottom
  on top must be bottom. Indeed any token entails the arrow made
  from its own domain and result, and top supplies its whole domain.
  Applying this argument three times proves collapse.

Now take increasing passing values f₀ ⊆ f₁ ⊆ ... at T. Fix the
outer tag, candidate C, and all argument values. Combine their finite
lists. Each stage passes the same test with C reduced to bottom and
those listed values. Its final result lies in this finite set. At a
fixed input application preserves inclusion and distributes over unions
of functions. Hence the increasing sequence of final results attains
its union at some stage. For each attained value pick one occurrence
and take the maximum of these finitely many indices. The union passes
at the original C. The stage can depend on the test. There is no
uniform stage or finite bound on the token sets themselves.
See finiteRange, closeLine and close.

For the quantified reader, [C019](../research/claims/C019.md) forbids
a passing upper bound on the increasing constant stages in this world.
For the Boolean reader, start at bottom and repeatedly apply
x ↦ C(λb.b ⊥ x x), now writing C for the constructor value.
By boolStages these stages pass. Their union d is closed under
entailment and passes by close. Finite dependence gives
C(λb.b ⊥ d d) ⊆ d. Apply the recursor at the accessible-tree
candidate with the step taking the recursive result at p true and
putting it under a marked node. The open equation and monotonicity
give a self-edge on the observation of d, contradicting accessibility.
This rechecks the recursive step in the new tag world. Neither
proof needs the map back into T.

## Two failed extensions

**Arbitrary unions fail on this same T.** Use two closed values that
ignore the outer tag and apply either the first or the second argument
to bottom. Both pass. Choose two incomparable principal token sets x,y
and the candidate {bottom,x,y}. Supply the two constant functions
returning x and y. The union of the two values returns x ∪ y, which
is none of the three choices. In Lean samples uses the first at zero
and the second thereafter. See chooseClosed, choosePass and fails.

**Even increasing sequences can fail for other mixed carriers.**
[MixedBoundary.lean](../formal/FrontierResearch/PolymorphicMatching/MixedBoundary.lean)
proves that if Q ends in the outer A, then

    T' = ∀A.(Q(A)→A)→A

admits an increasing sequence of closed passing values with no passing
upper bound in this world. This includes the Boolean and quantified
[packages from #62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630/notes/finite-specialisation.md).
It also proves that Q(A)→A cannot satisfy Keeps, since close would
then give a passing union.

Wrap a value as a constant along the result path of Q. Read it back
by supplying bottom at every input and tag zero with the smallest
candidate at each universal. These operations preserve the relevant
tests and read cancels wrap. At a handler h, start with bottom and
iterate x ↦ h(wrap x) exactly n times. Abstract over h and ignore
the outer tag. These values pass by induction and increase by
monotonicity. Test them at the candidate of finite towers starting
at bottom with successive values node(x), using the existing Height
marker and field. The handler q ↦ node(read q) passes and returns
tower n after n iterations. No passing upper bound exists. Its test
would give a tower i containing tower (i+1). Applying field i times
would put a marked node below bottom. See admittedSeq, increasingSeq,
atHandler and unbounded.

This last sequence is semantic. It need not be the diagonal sequence
of a proposed System F constructor. The next question is whether the
particular stages forced by a shared constructor and its projections
have a passing upper bound in some other interpretation when the
general increasing-union test fails. The argument does not decide #17.
