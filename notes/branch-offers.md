# Can the Mendler iterator inside a package remember every choice?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7713298172) · Starting revision ef206d062a3819855dc3fea48b21b04c29cca3f3 · [Earlier observation](earlier-choice.md) · [Question](../research/problem.md)

## Route before implementation

Investigate the same H and F as [C100](../research/claims/C100.md) and
[C125](../research/claims/C125.md). For the Mendler iterator M test
whether either body admits an open split into

    N(M) = ∀Y.(∀X.(X→M)→H(X)→Y)→Y.

The single-tip test in LimitedOffers fails as a general argument for
this carrier because M can itself detect the extra choice. Try to
separate the two uses of M. In a package request the map can return
an observation of M which already detects disjointness. In a step
of M the map returns an observation of the bound answer instead.

1. Use one initial world below a separate [C124](../research/claims/C124.md)
   star for each pair p of sets of bit strings. A view is a predicate
   now and a persistent predicate on each star. Require early truth
   to imply truth on every star. Test all arrows and quantifiers
   here and at all stars. Give the empty set of labels every view.
   At each star keep the C124 options and add fixed labels for the
   constantly true and false choices. Prove substitution and typing
   for compound instances. Keep a choice at 3 here whose restrictions
   are keys at all stars so the copy probes remain usable.
2. Write D for the collection of disjoint pairs. A selection of B
   accepts no token initially. It accepts all tokens at all worlds
   in the stars of B and nothing in the other stars. At labels 4 and
   5 give the initial menu the empty selection and each selection
   D ∪ {b} for b outside D. At 6 give the single-star selections
   and at 7 the selection of all stars. Make one change at a time,
   offering D at 4 or at 5. For each old guarded answer Y seek a
   b outside D such that any token true on all stars of D at Y
   is also true at Y on b. Check the 3 option and the singleton
   selections separately.
3. Prove that for fixed X, H(X) cannot gain any new early successes.
   For an added selection used inside its handler use the empty
   selection. A demanded payload on the added selection cannot
   pass early if its label has an available option here. For each
   available label some permitted option supplies the whole bag
   at a point on a star outside D. At earlier quantifiers with no
   available option the early obligation is vacuous. Later tests
   on each star use their original assignments.
4. At each star retain the disjointness observation and the C124
   merge property at fixed X. For a fixed bag of step requests of
   M and fixed set of required answer tokens, consider all
   persistent answers Y closed under the steps on a star and
   containing the required tokens there. Use the countable-certificate
   method of EarlierChoice.Core. Choose the answer K(p) consisting
   of the conclusions certified for all such Y under matching
   unions of pairs. Prove that K(p) is itself closed and contains
   the required tokens. Record it and the countable certificate
   of its inclusion. A collision between two complementary
   partitions should give a single b outside D on which K(b)
   contains every token true on all stars of D. Do not count
   the family of stars as countable.
5. For an unrestricted answer in a failure of M on the base menu,
   preserve its initial truth set. Replace its later assignments
   by the K(p) above with that set of required tokens. Check that
   closing the step requests still holds, using positivity of the
   premise in the answer, and that the conclusion still fails here.
   For a restricted answer use step 2. In each new request asking
   for D, use the answer's b to replace D by D ∪ {b}. The map to
   the answer should still pass since the extra star is covered.
   By monotonicity and step 3, the H premise should still pass.
   This should prove failure at the extended menu. Check all
   implications at intermediate worlds and the empty demand case.
6. In N(M) use a map on one token returning the C124 signal at M.
   Transport that signal by the open retraction J ≤ M. Require
   an H(X) input asking for some selected star. Thus only D can
   meet both requirements. Test both labels using two requests
   at answer 7. Check the prices for the M signal, including
   its possible unrestricted type demands. Try to obtain a rigid
   token passing on the two extensions and failing on the base.
7. Use the same H or F copy and single-request price calculation
   as LimitedOffers. Check that the copy preserves these extended
   tests for the same trace. Try to conclude using steps 3 and 5,
   then specialize from the actual full laws. If any step fails,
   check for a concrete counterexample. Keep the statement about
   N(M) separate from the unrestricted question. Review types,
   quantifiers, dependencies and controls. Run fresh builds,
   declaration audits, kernel replay, clean reproduction and joint
   import checks before publication on the personal branches.
