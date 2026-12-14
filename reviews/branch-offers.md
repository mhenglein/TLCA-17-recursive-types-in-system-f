# Review of the Mendler package exclusion

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7713298172) · [Argument](../notes/branch-offers.md) · [Checks](../results/branch-offers/checks.md)

## Source, scope and direction

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about
defining Mendler's recursive types. In the [source rule](../sources/mendler.md)
the recursor supplies both the map back to the recursive type and
the recursive results. The [open equation](../formal/FrontierResearch/Algebra/Law.lean)
at fresh result type and variables is the one used here. In H(U)
and F(U) the single U crosses two arrow domains. Both bodies are
positive. For the implications from the full laws read
[H](../research/claims/C100.md), [F](../research/claims/C125.md)
and [noLaw](../formal/FrontierResearch/LimitedOffers/Result.lean).
No converse is used.

The [endpoints](../formal/FrontierResearch/BranchOffers/Result.lean)
quantify over both closed programs with no restriction on their
shape. The split would recover the body variable after encoding.
The reverse composite is unconstrained. Separate implications for
the two recursor types prevent a vacuous requirement to give one
program both types. The positive iterator control refers to the
same [carrier](../formal/FrontierResearch/ChildRequests/Package.lean),
definitionally N(M). It establishes the iteration equation only.

## Logical tests

* At empty permission the initial world admits every live view,
  including those chosen by type instantiation. Demand zero and
  a demand containing one label 0 are different bags. The latter
  has no initial offer here. The [typing induction](../formal/FrontierResearch/BranchOffers/Typing.lean)
  checks arrows and quantifiers on all stars as well as here.
  Every initial assignment persists at its own labels. Terms
  and types can be weakened independently.
* The [payload calculation](../formal/FrontierResearch/BranchOffers/Fallback.lean)
  uses a single covering option for the entire bag, including
  repeats. At a label with no initial assignment only the later
  obligation remains. For this use coverage of arbitrary star
  options on the fixed overlapping branch. The two implications
  in [thin](../formal/FrontierResearch/BranchOffers/Thin.lean)
  point in opposite directions for the handler and H.
* In the [core calculation](../formal/FrontierResearch/BranchOffers/Least.lean)
  both arguments of an M request may be nonempty. The certificate
  for a given step can add its own X. The simultaneous certificate
  for a star ranges over worlds and tokens, never all X or all
  stars. [The record](../formal/FrontierResearch/BranchOffers/Match.lean)
  stores the parameters themselves as well as their H observations.
  Matching observations alone at unrelated parameters would not
  suffice for the union argument. Self-union proves minimality.
  The overlap b can depend on the step bag and required tokens.
  It is fixed before quantifying over the common return tokens.
* [Answer adjustment](../formal/FrontierResearch/BranchOffers/Answers.lean)
  shrinks the later answer only for unrestricted permission.
  The initial set is identical. The later conclusions of the
  steps hold by closure. At the initial world the smaller map
  target strengthens a premise and keeps the old conclusion.
  For singleton selections no token passes all disjoint branches,
  since there are at least two such branches.
* The [two requests](../formal/FrontierResearch/BranchOffers/Fork.lean)
  at 4 and 5 are valid simultaneously on every star. The H input
  checks existence of a selected branch and the map rules out
  overlap. This gives exact verdicts for all m, including m = 0.
  No token at a stable type can give these verdicts. In particular,
  N(M) does not retract into M.

## Same observation, different demands

[The price proof](../formal/FrontierResearch/BranchOffers/Rigid.lean)
does not assume that the inner signal has only nonempty type
demands. It uses its rigidity under two weakenings of closed S.
The chosen trace carrying the J token gives this rigidity and
the disjointness verdicts at S for every pair.

For the outer copy, at both [H](../formal/FrontierResearch/BranchOffers/Read.lean)
and [F](../formal/FrontierResearch/BranchOffers/Copy.lean) the
answer can request the original initial verdict and accept
everything later. In the other direction label 3 supplies a
permitted instance here and on each star. At F the auxiliary H
token passes even at the initial world. The same trace from the
putative split transports initial tests and rigidity and forces
the empty result path by the [raw comparison](../research/claims/C122.md).
A different trace for each test would not give the contradiction.

[The price count](../formal/FrontierResearch/LimitedOffers/Price.lean)
uses the empty outer type demand and rigidity of the copy.
The outer answer variable occurs only in the return of each
request because S is closed. Constant unit price counts one
request with multiplicity. No bound on that request's internal
bags is needed. An empty type demand there permits the original
view with empty permissions. A nonempty demand cannot fit both
distinct singleton labels. Thus one extension adds no needed
assignment at the request. Apply [the transfer](../formal/FrontierResearch/BranchOffers/Upper.lean)
at that extension.

## Controls and limits

The [single-tip test](../formal/FrontierResearch/LimitedOffers/Fork.lean)
gives an explicit counterexample to its own stability property at
M. The new stability property differs because it varies selections
of entire stars. The audit checks both verdicts, the iteration
example, both open exclusions, both full-law consequences and the
interval theorem. These are tests of the quantified statements.
They do not enumerate candidate programs.

No bound on the complexity of all System F types follows. Neither
a uniform interpretation nor an impossibility theorem for every
carrier has been proved here. The [approved question](../research/problem.md)
remains open.
