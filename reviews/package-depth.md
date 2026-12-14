# Review of finite package depth

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7714257284) · [Proof](../notes/package-depth.md#how-the-depth-comparison-works) · [Checks](../results/package-depth/checks.md)

## Which question was checked?

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) concerns
Mendler recursion in System F. The [source](../sources/mendler.md)
counts the arrow domains on the path to the variable. In
N(U) = ∀Y.(∀X.(X→U)→H(X)→Y)→Y the path to U crosses two.
F adds two more. Hence D(U) = F(N(U)) has one positive occurrence
and uses no fixed point internally. The argument uses just the
least fixed point rule. It does not require any η law for the
recursive type.

The type [recursion](../formal/FrontierResearch/Interaction/Live.lean)
binds the abstract X inside the result Y. The free type argument
of N must move under two more binders. The closed package helper
alone on a variable would capture it. [Body.pack](../formal/FrontierResearch/PackageDepth/Body.lean)
lifts twice. The audit checks D on a free variable and D(M).
The specializations to an arbitrary closed R and the generic
step's typing are separate theorems.

[Algebra.Law](../formal/FrontierResearch/Algebra/Law.lean) uses
open variables for step and payload. The decoder specializes
to result D(R) and applies the first map of the step to the
stored map's return. No call to the recursive results is needed.
[Equation](../formal/FrontierResearch/PackageDepth/Equation.lean)
moves the payload to a fresh index before substituting the step.
At the identity map, reducing the composition and contracting both
levels of handlers proves recovery of the payload itself. The
conversion predicate is raw βη congruence with the two endpoints
typed through the constructor and decoder. This implication also
covers typed βη derivations, which forget to raw derivations.
No converse or right inverse is used.

## Semantic review

An independent read of the frame, transport, extension and depth
proofs found the following boundaries.

- All choices persist to later worlds. Transport is for one
  observation on an actual trace. It does not assert that every
  token of the target is reached. The equality comparing the
  initial frame to the star interpretation assumes persistent
  environments. The uses for M, its field and the input to the
  first package supply them.
- A change affects one label **at the root**. Both test 4
  copies have the same later interpretation in all three tests.
  The restriction argument extends an arbitrary assignment on
  one copy, and the old root choices restrict to permitted ones.
- For the first frame, the least-answer proof keeps its existing
  hypotheses. The two additional constant options satisfy the
  common-return requirement separately. For a successor frame,
  the adjusted answer from the base copy is intersected with each
  selected answer. The root conclusions do not change. A single
  selected copy would break the argument for a restricted answer.
- Stability at both the previous and current roots is needed for
  the package comparison. In the single-request obstruction, only
  the current root is needed. It applies at empty result paths.
  The transport through H or F supplies exactly such a path.
- In the height inequality the two inner types need not coincide.
  The lower bound uses only J ≤ S and the upper bound only T ≤ M.
  For the D consequence the initial disjointness comparison comes
  from [Seed](../formal/FrontierResearch/PackageDepth/Seed.lean)
  before any test of the package input. Thus R need not be
  above J or below M to obtain the necessary condition.

## Limits

A separate attempt to refute the condition found no justification
for induction directly on the syntax of an arbitrary R. Domains
reverse inclusion. Empty type demands permit all persistent
predicates, and empty type demands on a result path do not bound
the bags in its arguments. At height n the constructed token can
depend on n. Neither the finite size of one token nor the finite
syntax of R supplies a uniform bound.

The [next test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7715128375) asks whether a fixed type
can tell an empty or full selection from a proper nonempty one.
Even a positive example for that question would be a semantic
test, with no constructor or recursor.
