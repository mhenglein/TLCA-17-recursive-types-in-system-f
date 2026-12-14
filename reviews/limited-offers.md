# Review of the package exclusion

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712964684) · [Proof](../notes/limited-offers.md) · [Checks](../results/limited-offers/checks.md)

The [source](https://tlca.di.unito.it/opltlca/problem17.pdf) asks
about Mendler's recursive types. We compared the
[rule](../sources/mendler.md) and [project interpretation](../research/problem.md).
The bodies H and F are positive in the indicated argument. In each
case the occurrence crosses two domain edges. In
[noLaw](../formal/FrontierResearch/LimitedOffers/Result.lean)
the premises retain the closed constructor and recursor types.
[C100](../research/claims/C100.md) and [C125](../research/claims/C125.md)
specialize the full equations with independent variables to the
corresponding open splits. The result concerns those two bodies
at the indicated carriers.

## What forces the same observation

C117 yields an actual trace for each input. The raw comparison,
the priced test and every menu use that same trace. The H input
has **empty** outer demand, distinct from a single 0. The C124
copy with a single 0 could leave a guarded answer and would not
justify the price calculation. The proof uses a fresh copy with
the same inner label 3. It checks the entire cone of later worlds.
In particular there is no equivalence identifying an arbitrary
handler implication with just its value at the root.

[Price](../formal/FrontierResearch/LimitedOffers/Price.lean)
sets all local tariffs except the outer one to zero. At the
inner binder its calculation treats both possibilities for the
type demand. The de Bruijn index 1 refers to the outer answer.
The two input types are well scoped at depth one because S is
closed. Only the return remains. Rigidity allows the calculation
with every outer tariff, including the constant one used to
count multiplicities. It does not imply a bound on the two input
bags. For other uses of the outer variable this calculation might
change.

## What forces different requests

In [Handler](../formal/FrontierResearch/LimitedOffers/Handler.lean)
the substitute for the added B may depend on the world of the
answer. This is legitimate because the original handler is
universal in B and can test both earlier maps again at that world.
At a tip there is an exact local substitute. At the root,
[totalTip](../formal/FrontierResearch/LimitedOffers/Menu.lean)
gives one permitted choice covering an entire simultaneous bag
at a different tip. Separate choices for individual arguments
would not justify the payload implication.

At N(S) the relevant handler demand may have mixed labels, one
repeated label, or no labels. [eitherQuiet](../formal/FrontierResearch/LimitedOffers/Single.lean)
uses the fact that the first and second new options cannot both
be required by one demand. An empty demand can reuse the same
predicate with empty permissions. The proof does not require
it to retain the same nonempty permissions. The local alternative
in `cause` is an actual map request and a change at its result.
The statement does not assert that this result alone is an
inverse. The tip comparison is an induction under arbitrary free
assignments, with agreement needed only at the tip in question.

For the [lower observation](../formal/FrontierResearch/LimitedOffers/Fork.lean)
the seed has precisely the required behavior, including on all tips.
Both constants fail one of the two demands. The package
observation is rigid before transport. Nothing in the upper
argument assumes its shape for the output. All constructor and
decoder terms at the two displayed types are covered.

## Falsification and scope

The same observation with the answer in place of the seed works at
M, giving a formal counterexample to stability there. The theorem
about the open comparison J ≤ M uses the earlier typed programs.
The impossibility of the reverse direction follows from the new
three tests. At N(M) this leaves the earlier constructor-specific
exclusion in force. The grammar for stable types is sufficient.
No completeness, exclusion at arbitrary carriers, or definition
of recursive types follows.
