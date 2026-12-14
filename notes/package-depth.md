# How many nested packages can a carrier recover?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7714257284) · Base f3cf2cdfa62d73b6622fb9bbbb82f52dc67c9099 · [Previous result](branch-offers.md) · [Problem](../research/problem.md)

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
