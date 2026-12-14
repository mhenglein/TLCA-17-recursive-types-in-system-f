# Review of the fixed type at all heights

14 December 2026 · [Issue 115](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/115) · [Proof](../notes/partial-selection.md) · [Checks](../results/partial-selection/checks.md)

## Quantifiers

[C151](../research/claims/C151.md) obtains a necessary observation
condition from an actual split for D(X) = F(N(X)). This proof fixes
one finite closed System F type R. For each height n it constructs
some token at R passing 4 and 5 and failing 0 with rigidity and
an empty result path. Test 4 and test 5 are evaluated separately.
The term, encoder and decoder do not appear in this condition.
The observation can change with n. Therefore no reverse implication
to the [open law](../formal/FrontierResearch/Algebra/Law.lean)
has been established.

## First type V

An independent reading of the five modules through
[Escape](../formal/FrontierResearch/PartialSelection/Escape.lean)
confirmed that the type is fixed, the cutoff in the observation
varies and the height index for escape is k+1. In detail,

- The first label after the previous cutoff and its successor
  both admit the empty and full selections in test 0. Only one
  of the two gets the additional selection in each changed test.
  Two separate requests are needed.
- In the gate, the first arrow tests absence of a selected copy.
  A fresh empty predicate makes its E result impossible. The
  second checks every copy, including the base one. At the root
  the two continuation inputs negate these tests. In the new
  selection, both negations hold. Consequently the W request
  **fails**, so the V observation passes.
- Checking the last argument solely at the root would leave
  the later quantifiers unjustified. The [proof at every later
  point](../formal/FrontierResearch/PartialSelection/Boundary.lean)
  chooses the constant true predicate and forces the result even
  under an arbitrary later choice of answer.
- V has a gap at every successor without relying on the previous
  observation. Its demands along the result path start nonempty.
  This alone does not prove the exact C151 condition for V.

The [separate price argument](../formal/FrontierResearch/PartialSelection/Cost.lean)
uses a trace of an assumed split for D, including the required
empty-path conclusion. A unit charge on label 1 leaves the F
support label 3 free. The N observation ignores the field. Its
cost is −1. On V all universal binders below the outer binder
are negative, including the one in E. The standard plan on an
empty path costs at least zero. The exclusion of the full law
uses the already checked [open specialization](../formal/FrontierResearch/PackageDepth/Equation.lean)
from C151. There is no requirement on the shape of the programs.

## Second type R

The height-zero observation at N(J) uses the first frame, where
the successor proof about empty and full selections is inapplicable.
The Church sum has two continuations. At each height the chosen
observation uses just one. At the unrestricted answer binder,
the predicate which holds precisely when the input passes at that
world is persistent. This justifies the converse to persistence
in the branch comparison. The price argument uses arbitrary answer
relations only at the empty label demand. It proves equality at
**every integer cost** in the zero tariff. It does not assert
an open retraction into the sum.

The F wrapper clears the result path using
[absence](../formal/FrontierResearch/EmptyPath/Spine.lean).
[Its truth comparison](../formal/FrontierResearch/PackageDepth/Read.lean)
requires the common choice at label 3 and holds for each frame.
The sum itself need not already have an empty result path.
[The final theorem](../formal/FrontierResearch/PartialSelection/Result.lean)
combines these with the earlier upper bound at height k. R has
positive universal binders in its arguments. The signed exclusion
for V supplies no conclusion about D(R) ≤ R. The only established
escape direction is from each displayed type into a hypothetical
upper tower. Neither claim precludes a tower embedding in the type.

## Cross-check of the final proof

A second independent read at ca08ac0 checked the remaining five
modules. It confirmed the polarity calculation on empty paths,
the unit price with uncharged support, both sum comparisons at
every integer cost, and the two separate height cases in the
final witness. The conclusion about towers always requires the
upper base T to satisfy T ≤ M.
