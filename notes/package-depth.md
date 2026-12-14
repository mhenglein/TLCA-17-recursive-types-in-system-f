# How many nested packages can a carrier recover?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7714257284) · Base f3cf2cdfa62d73b6622fb9bbbb82f52dc67c9099 · [Previous result](branch-offers.md) · [Problem](../research/problem.md)

## Result

For example, two packages over J cannot be recovered from one
over M. No encoder and decoder work, even if the constructor is
changed. The [Lean result](../formal/FrontierResearch/PackageDepth/Depth.lean)
allows any finite heights. Write U ≤ V for closed typed maps
U → V and V → U which recover a free variable of U by βη conversion.

    P(X) = ∀Z.Z→X
    H(U) = ∀A.(∀B.(B→U)→(B→A)→P(B)→A)→A
    F(U) = ∀A.(H(A)→U→A)→A
    J = ∀Y.(H(Y)→Y)→Y
    M = ∀Y.(∀X.(X→Y)→H(X)→Y)→Y
    N(U) = ∀Y.(∀X.(X→U)→H(X)→Y)→Y
    B(0,U) = U
    B(k+1,U) = N(B(k,U))
    D(U) = F(N(U))

All inserted arguments avoid capture. J ≤ M is [already known](../formal/FrontierResearch/EarlierChoice/Retract.lean).
For closed S,T and natural numbers k ≤ n we have the following.

- If J ≤ S and T ≤ M, then B(n+1,S) ≰ B(k,T).
- If J ≤ S ≤ M, then at B(n+1,S) neither H nor F has an
  open split or a full Mendler recursor and constructor.
- Fix the **one** positive body D. If a closed type R admits D(R) ≤ R,
  it has a rigid observation with empty result path distinguishing the
  two changes from the base at **each** height n. The observation
  can depend on n. Thus R ≰ B(k,T) for every T ≤ M and every k,
  including zero. The [open full law](../formal/FrontierResearch/PackageDepth/Result.lean)
  implies this same restriction. No J ≤ R hypothesis is needed.

The last assertion excludes every retract of an arbitrary finite
tower over M. We have no upper bound of this form on every closed
System F type. This leaves [Problem 17](../research/problem.md) open.

[Review](../reviews/package-depth.md) · [Reproduction](../results/package-depth/checks.md)

## Route before implementation

Write P(X), H(X), F(X), J, M and N(S) as in [BranchOffers](branch-offers.md).
For closed S let B(0,S) = S and B(k+1,S) = N(B(k,S)).
Test H and F splits into B(k+1,S) for all k when J ≤ S ≤ M.
Try to force a different observation at every level and prove
B(k+1,S) ≰ B(k,T) for J ≤ S and T ≤ M. Seek a necessary condition
on an arbitrary carrier supporting arbitrarily many such layers.
Check separately whether the condition alone excludes every type.

1. Use Kripke frames with a root and persistent choices of views
   at every world. Allow all persistent views with empty labels.
   Require a common choice at 3. Above a fresh cutoff every label
   allows both constant predicates. For any offered label set some
   later world should admit a single choice covering all tokens
   there. Changing a test may change the predicate options but
   should not remove the entire supply at a label set.
   Check interpretation at all future worlds, weakening, substitution
   and the C117 trace comparison for terms.
2. For a starting frame use the initial world of BranchOffers and
   one C124 star per pair p. Also allow both constants for every
   label from 8 on at the initial world. They satisfy the common
   return property. Recheck thinning and answer adjustment for M,
   and preserve the two guarded requests at 4 and 5. Take a closed
   S that receives a signal from J by retraction. For T ≤ M the
   earlier no-gain result should transfer to T. Empty demand must
   still range over every persistent predicate.
3. For the next level use two incomparable copies of the previous
   frame over a new root. Fix one copy to test 4 and the other to
   the base test. Add four fresh labels at the new root. The first
   two allow the empty selection and the selection of both copies.
   At one or the other also allow the selection of just the first
   copy in tests 4 or 5 respectively. Use the third label to select
   either single copy and the fourth to select both. A selection is
   false here and constant on each copy. Higher labels offer both
   constants, and 3 retains a common choice. Prove agreement of
   the full later interpretation with each old test on its own
   subtree. Restrict and extend arbitrary assignments, including at
   a quantified variable.
4. Show H at fixed input cannot gain success under a change of
   label options. Replace the new selection by the empty selection
   in its handler. Any payload demanding an available label set
   must pass somewhere on the unselected copy where that selection
   is false. If a set is unavailable in one copy it should be
   unavailable in the other. Check all intermediate worlds.
5. Suppose success in test 4 implies base success for U at the
   previous level. In N(U), replace the new selection by both
   copies. All demanded maps into U should still pass by this
   implication and persistence. H is positive and has step 4.
   This would prove the implication for N(U) at the next level
   without any assumption on U at the new root. Conversely, if
   a rigid token at U distinguishes the two copies, use it as a
   map return. Also ask for an H observation needing a selected
   copy. Only the new selection works. Obtain the two-request
   test and check the actual prices with arbitrary inner demands.
6. Try to exclude H and F splits at the current package by copying
   this observation with empty result path as in C126 and
   BranchOffers. Recheck both directions in the new frame. Price
   forces exactly one request. One change should be invisible to
   that request, even in the case of no label demand. Check the
   base level separately. Use the established split implications
   from the full open laws. Give precise general consequences and
   limits. Test the next layer as a control against extrapolation.
7. Verify imports, proof statements, dependency axioms and fresh
   kernel replay. Review independently. Check with the current
   main imports and reproduce from a clean commit before pushing
   the verified result on personal branches.

## Correction during the proof

Step 5 also needs stability of U at the **new** root. For example,
a map demanding no X input still tests its U return there. The
two-copy design has a second defect. Selecting just the first copy
at the third label gives the answer in M exactly the predicate
needed to recognize the new option. Duplicate the test 4 branch.
Now the new option selects both test 4 copies. At the third label
one can still choose any single copy. No such choice covers both.

To propagate stability of M, keep a stronger implication. For any
bag l and persistent initial answer satisfying all step requests
in l under test 0, find a smaller persistent answer with the same
root set satisfying l under test 4. At a new root, keep the base
copy unchanged. Intersect the answer on one test 4 copy with the
smaller answer obtained from the base copy. The intersection
should still meet the steps because the two answers occur only
as map target and final result. The base copy now includes every
common map return. Check all later worlds separately and check
restricted answers directly. At the starting frame try the same
implication using the least-answer calculation of BranchOffers.

## How the depth comparison works

A token is one observation in the multiset interpretation. In
a [frame](../formal/FrontierResearch/PackageDepth/Frame.lean)
the predicate for a type variable assigns a set of tokens to each
world. Membership persists at later worlds. A function observation
tests a finite bag of inputs and a return at every later world.
A universal type tests each permitted choice of predicate whose
labels cover the finite demand. An empty demand admits all
persistent predicates. Test numbers 0, 4 and 5 index the offers.
A [split](../formal/FrontierResearch/PackageDepth/Typing.lean)
transports every observation along one trace, preserving membership
in both directions for every frame and test. A rigid token admits
exactly cost zero when all rates vanish.

Say a type is stable in a frame if every token passing any test
passes 0. A token witnesses a gap when it is rigid, passes 4
and 5 and fails 0. Stability descends along ≤. A gap passes
upwards. These assertions require the same trace for all three
answers.

### How to add a level

The starting frame has a root below the disjointness tests of
[BranchOffers](branch-offers.md). The two additional constant
options at each label from 8 on leave the old comparisons valid.
The [translation](../formal/FrontierResearch/PackageDepth/Bridge.lean)
checks equality with the former two-part interpretation extended
by those options, for all persistent environments.

For any frame A, put a new root below **three** separate copies of A.
One copy runs test 0. Both others run test 4. Each keeps its own
order and all its old offers. The new root has four fresh labels
starting at the cutoff of A. The label numbers grow with the height.
A selection is false at the root and true on the entire subtree of
each selected copy. The old root choices for the four labels are

| Offset | Choices |
| --- | --- |
| 0, 1 | Select none or all |
| 2 | Select any single copy |
| 3 | Select all |

Test 4 adds selection of the two test 4 copies at offset 0.
Test 5 adds it at offset 1. Later offers for these labels include
both constants. An offer still has a witness in the other test
at the same world, possibly with a different predicate. Restricting
assignments to a copy gives the old interpretation there, including
under a [quantifier](../formal/FrontierResearch/PackageDepth/Restrict.lean).
No comparison of distinct tests at the new root follows from this alone.

### Lower bound

At the first level take a rigid observation of S which at the
branches recognizes exactly disjoint pairs. This follows from
J ≤ S by [transport](../formal/FrontierResearch/BranchOffers/Result.lean).
At later levels take the previous gap. It recognizes precisely
the two test 4 copies among the three roots. Call the recognized
branches good.

In N(S), demand two uses of the field, with offsets 0 and 1. Each
use needs a map and an H input. The map returns the previous token,
so passes exactly when every selected branch is good. The
[H observation](../formal/FrontierResearch/PackageDepth/Spot.lean)
uses offset 2 to require a nonempty selection. At the root only the
new option meets both conditions. With answer offset 3 the two
requests together [pass exactly tests 4 and 5](../formal/FrontierResearch/PackageDepth/Arm.lean).
The proof checks the later worlds separately. The
[price calculation](../formal/FrontierResearch/PackageDepth/Price.lean)
keeps rigidity after inserting the older token under the new binders.
Thus B(n+1,S) has a gap at height n.

### Upper bound

The first frame keeps every M token stable. For an unrestricted
answer satisfying a given bag of steps, take the least answers
on the old stars preserving the root conclusions. This gives a
smaller answer with the same root set satisfying the steps under
the enlarged test. [The proof](../formal/FrontierResearch/PackageDepth/FloorStep.lean)
also checks the two added constant offers.

At the next root repeat this adjustment on the test 0 copy.
Leave that copy unchanged in the final answer. On **each** test 4
copy intersect the old answer there with the adjusted one.
[Intersection](../formal/FrontierResearch/PackageDepth/Held.lean)
preserves all step obligations. A map into the intersection works
in either answer, so each gives its required conclusion. The new
root is unchanged. A return present on both selected copies is
now present on the test 0 copy. Thus a map on the new selection
also works on the full selection. Restricted answers already have
this property because no single copy covers both selected ones.
The [H comparison](../formal/FrontierResearch/PackageDepth/Thin.lean)
handles the second argument. This proves the stronger adjustment
and stability of M at every height.

If U is stable both before and after adding a root, N(U) is stable
after adding it. For map demands with an input, the old implication
allows the full selection in place of the new one. For empty inputs
the U return may be tested directly at the new root. Here we need
the second stability assumption. [Induction](../formal/FrontierResearch/PackageDepth/Iterate.lean)
now gives stability of B(k,T) at every height n ≥ k if T ≤ M.
This contradicts the lower bound for a split from B(n+1,S).

### Splits at the same height

Either an H or an F split into R [copies](../formal/FrontierResearch/PackageDepth/Copy.lean)
every rigid R token to another rigid token at R with empty type
demands along the result path. The copy agrees in **all** frames.
For R = B(n+2,S) use its gap at height n+1. Rigidity and empty
demand force the copy to have exactly one field request. One of
the two changes leaves that request's choices unaffected. By
[stability of the inner type](../formal/FrontierResearch/PackageDepth/Upper.lean)
at this height, passing that change implies passing 0. This is
impossible. The first package uses the earlier interval result.

### A necessary condition at arbitrary carriers

For an open split D(R) ≤ R, the F input can ignore N(R) and use
[the disjointness observation](../formal/FrontierResearch/PackageDepth/Seed.lean).
This gives a starting observation in R itself. Add a package to
produce a gap in N(R). The F observation with a silent H input
reads that gap back exactly. Transport along the split gives a
rigid empty-path gap at R. Repeat at each higher root with the
same two programs. The [induction](../formal/FrontierResearch/PackageDepth/Necessary.lean)
has no height bound and assumes no form for R.

Finally specialize the full rule for D to answer D(R). At abstract
X use the supplied j : X → R, ignore the recursive answer and map
D(X) into D(R). The F handler leaves its H argument unchanged.
On a package, postcompose each stored map w with j. At j = id
the new map contracts to w. Term and type η contract the package
handler, package, F handler and outer value in turn. The
[typed term](../formal/FrontierResearch/PackageDepth/Body.lean)
and [conversion](../formal/FrontierResearch/PackageDepth/Equation.lean)
are checked directly on an open variable.

**Next question.** Can a fixed finite type outside the towers
support all these gaps? Even if it can, the split must preserve
the verdicts on the same trace as each test varies.
