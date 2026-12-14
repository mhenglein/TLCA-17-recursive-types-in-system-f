# Can the Mendler iterator inside a package remember every choice?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7713298172) · Starting revision ef206d062a3819855dc3fea48b21b04c29cca3f3 · [Earlier observation](earlier-choice.md) · [Question](../research/problem.md)

## Result

**No two closed typed programs give open recovery for H or F at
N(M).** The [constructor and iterator](../formal/FrontierResearch/ChildRequests/Package.lean)
on this carrier do satisfy the H iteration law. The
[exclusion](../formal/FrontierResearch/BranchOffers/Result.lean)
allows a different constructor and any decoder. It also rules out
the full Mendler law for each body at this carrier.

Write A ≤ B for a pair of closed typed maps A → B and B → A
whose composite on a free variable of A is βη equal to that
variable. For **any** closed S with J ≤ S ≤ M, the same exclusions
hold at N(S). In fact J ≤ S alone implies N(S) ≰ M. This includes
N(M) ≰ M. We have no general bound S ≤ M.

The verified parent is [LimitedOffers](limited-offers.md) at
7e9eb0b. Its single-tip changes distinguish M, so its hypothesis
fails here. The argument below varies whole branches instead.
[Review](../reviews/branch-offers.md) · [Checks](../results/branch-offers/checks.md)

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

## Argument

### The package and the iterator

Use the following closed type schemes with fresh bound variables.

```text
P(X) = ∀B.B→X
H(U) = ∀A.(∀B.(B→U)→(B→A)→P(B)→A)→A
F(U) = ∀A.(H(A)→U→A)→A
J    = ∀A.(H(A)→A)→A
M    = ∀Y.(∀X.(X→Y)→H(X)→Y)→Y
N(S) = ∀Y.(∀X.(X→S)→H(X)→Y)→Y
```

The difference between M and N(M) occurs at the map out of X.
At N(M) the map returns the fixed type M. At M the map returns
the current answer Y. We will vary Y when checking M, keeping its
initial verdicts. We cannot do that to the fixed M inside N(M).

### Two changes to the choices of X

A token is a semantic observation in the [resource model](../research/claims/C117.md).
For each pair p of sets of infinite bit strings, take a separate
[C124 star](../research/claims/C124.md) with root and tips indexed
by a position and a Boolean. Add an initial world below all stars.
A [view](../formal/FrontierResearch/BranchOffers/Offers.lean) gives a
set of accepted tokens here and a persistent predicate on each
star. Every token accepted here must pass at every star root.
Arrows and quantifiers check the initial world and every later
world. A type demand is a bag of labels. An offered assignment is
tested if its allowed labels contain the whole demand. The empty
label set admits every live view. This covers all compound type
instances by [substitution and typing](../formal/FrontierResearch/BranchOffers/Typing.lean).

Let D consist of the pairs with disjoint components. Selecting a
region means accepting nothing initially and accepting everything
at every world of just the selected stars. For example, if b has a
string in both components, selecting D ∪ {b} accepts the extra
branch b. The initial choices with nonempty permissions are as follows.

| Singleton label | Base options | Extra option in the indicated test |
| --- | --- | --- |
| 3 | Fixed key for tip (0,false) on every star, nothing initially | None |
| 4 | Select ∅ or D ∪ {b} for any b outside D | Select D in test 4 |
| 5 | Same as 4 | Select D in test 5 |
| 6 | Select any single star | None |
| 7 | Select every star | None |

Use test 0 for the base. The stars themselves never change.
At each star allow both constant predicates at every singleton
label ≥ 4, in addition to the original C124 assignments. Thus
each initial choice remains available on each later branch.
[Star](../formal/FrontierResearch/BranchOffers/Star.lean) also
checks that the original labels still work and the C124 union
argument still applies.

### Why M gains no successes

1. At fixed U, every H(U) token passing an extended test passes
   the base. In a step with the new selection D, substitute the
   empty selection. Both map premises transfer to a smaller
   domain. For P, every available initial permission in the base
   has an option accepting the whole argument bag at some world
   on a fixed overlapping branch. An accepted P for D would
   require D there. On the later stars use domination from that
   overlapping branch to rule out the same premise, including
   labels unavailable initially. See [discard](../formal/FrontierResearch/BranchOffers/Fallback.lean)
   and [thin](../formal/FrontierResearch/BranchOffers/Thin.lean).
2. Fix a bag of M step requests and the initial answer set C.
   At star p an acceptable answer contains C at its root, is
   persistent and satisfies every request. Form K(p) from the
   conclusions certified as follows. For each conclusion there
   must be a countable list of parameters X such that when
   H(X) agrees on p and q for all listed X, the conclusion holds
   for every acceptable answer on the componentwise union p ∪ q.
   By taking q = p, K(p) lies in every acceptable answer at p.
3. [K(p) is itself acceptable](../formal/FrontierResearch/BranchOffers/Least.lean).
   Its initial tokens and persistence follow directly. Combine
   certificates over all worlds and tokens of this one star to
   place K(p) in every acceptable answer at a matching union.
   For a particular step premise at X also record X. A map into
   K(p) then maps into the answer at the union. The H(X) premise
   holds at both matching stars, hence at their union by C124.
   The request forces its conclusion at the union. This certifies
   that conclusion in K(p).
4. Record both the list and the H predicates for the simultaneous
   inclusion from step 3. Each record uses only countably many
   bits. Two different partitions of the form (A, complement A)
   have equal records by [the diagonal argument](../formal/FrontierResearch/BranchOffers/Match.lean).
   Their union b has overlap. Thus K(b) contains the conclusions
   of one disjoint branch and in particular all tokens common
   to every disjoint branch. One b works for every such token.
5. For an unrestricted answer Y satisfying the base requests,
   use K(p) on each star and preserve Y here. Maps to the smaller
   answer still map to Y, and initial conclusions are unchanged.
   For a restricted answer leave Y unchanged. Its listed form
   already gives such a b, using two different disjoint pairs
   for the singleton case. Now replace any added X selecting D
   by the old selection D ∪ {b}. All maps to the adjusted answer
   still pass because b accepts all common returns. The H input
   passes by step 1 and positivity. This [restores the requests](../formal/FrontierResearch/BranchOffers/Iterator.lean)
   under the extension without changing an initial failure.
   Hence success at M implies base success.

### Why the package behaves differently

The [J token](../formal/FrontierResearch/BranchOffers/Signal.lean)
recognizes exactly D on the stars by the original bit comparison.
It has only cost zero at the zero tariff. Call such a token rigid.
A retraction J ≤ S transports both properties to a single token
at S. Likewise S ≤ M transports the implication from extended
success to base success back to S. In particular use the known
[J ≤ M](../formal/FrontierResearch/EarlierChoice/Retract.lean)
and step 5 for S = M.

Build [two requests](../formal/FrontierResearch/BranchOffers/Fork.lean)
at N(S), one for 4 and one for 5. In each, the map sends an
argument to the S token. It passes just when every selected
branch is disjoint. The [H input](../formal/FrontierResearch/BranchOffers/Spot.lean)
uses 6 to require at least one selected branch. Only the added
choice meets both conditions. At answer 7 the conclusion fails
initially, so the pair of requests passes either extension and
fails the base. All later tests pass. At the zero tariff both
requests cost zero, using [weakening](../formal/FrontierResearch/BranchOffers/Rigid.lean)
for the enclosed S token.

Suppose an H or F split existed at N(S). The [copy proof](../formal/FrontierResearch/BranchOffers/Copy.lean)
gives one rigid token with an empty result path and the same
three initial verdicts. The [price equation](../formal/FrontierResearch/LimitedOffers/Price.lean)
then counts exactly one request. At least one of 4 and 5 adds
nothing required by that request. For that extension the maps
transfer by stability of S and the H inputs by step 1. Therefore
the copied token [must pass the base](../formal/FrontierResearch/BranchOffers/Upper.lean).
This contradicts its verdicts.

## Limits and next question

This rules out both full laws through their open split consequences
at these packages. No claim limits all candidate types to packages
or to the interval. In particular N(M) itself fails the new stability
test, so a second package around it needs a further argument.
Can a family of such tests put a finite bound on the number of
successive packages recoverable inside any fixed System F type?
