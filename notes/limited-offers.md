# Can any constructor work at the package over J?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712964684) · Base ef206d062a3819855dc3fea48b21b04c29cca3f3 · [Problem](../research/problem.md) · [Earlier result](earlier-choice.md)

## Result

**No two closed typed programs split H(N(J)) or F(N(J)) into
N(J) on a free variable.** This [removes the constructor
restriction](../formal/FrontierResearch/LimitedOffers/Result.lean)
in the earlier result at the package over the Church iterator.
The proof works for N(S) with S in a larger class, including the
Church folds of all finite powers of H. It excludes both full laws
there. The same proof leaves N(M), the package over the Mendler
iterator, open.

There is also a [strict comparison](../formal/FrontierResearch/LimitedOffers/Strict.lean).
J is a retract of M under open βη conversion. M is not a retract
of J. No parametricity or definability of an arbitrary semantic
choice is assumed.

[Review](../reviews/limited-offers.md) · [Checks](../results/limited-offers/checks.md)

## Route before implementation

Use [H](../research/claims/C100.md), [F](../research/claims/C125.md)
and N(S) = ∀Y.(∀X.(X→S)→H(X)→Y)→Y. Try to exclude both H(N(S)) ≤ N(S)
and F(N(S)) ≤ N(S) on a free variable without restrictions on
either program. First take S = J, the C124 Church iterator. Check M,
the Mendler iterator, separately. Seek an implication for general T.

1. On the C124 star keep the base answer at 0 and all single tips at
   3. At 1 and 2 offer the empty and total predicates. In one test
   also offer one selected tip at 1. In another offer that tip at 2.
   Require every persistent assignment at empty labels. At any
   enabled label and tip a single choice must cover all tokens there.
2. Try to prove H(X) at any fixed X cannot gain a success on adding
   the option. An inner handler may have to examine an extra choice.
   At the root it should be enough to use the empty choice because
   any payload P expecting a single selected tip would need it on
   every tip. At individual tips use the matching constant choice.
   Recheck nested arrow domains at different worlds. Transfer to J
   and arbitrary compositions where the variance permits it.
3. Take a token at S failing at the root but passing at every tip.
   In a package request ask for 1, send one X argument to this S
   token, and demand H(X) testing existence of a tip at which X
   accepts a given token. Then only the new choice should work.
   Use two such requests with labels 1 and 2 at answer 0. Seek
   a guarded token passing both extended policies and failing
   the original one. Check what happens at M itself.
4. Lift a rigid token through an H or F layer with empty outer
   demand. Follow [C126](../research/claims/C126.md) to force an
   empty result path and the same prices and tests. At N(S) with
   such a path prove exactly one request by varying the outer Y
   prices. Although that request quantifies over X, Y is used only
   for its result. Pick one of the two policies which adds no new
   option at that X demand, treating an empty demand separately.
   Prove that success on that side implies success on the base.
5. Check the actual splits and implications from the full laws.
   Review counterexamples, independence of guards, costs and empty
   permissions. Audit declarations, run clean Lean and fresh kernel
   replay, repository checks, reproduction and combined imports
   before pushing the verified milestone. Shared files remain with
   the coordinator.

## Why two requests matter

Here are the bodies and carriers. For a split U ≤ V the maps have
types U→V and V→U and their composite on a free U variable is the
identity by term and type βη. The reverse composite is unrestricted.

    P(X) = ∀Z.Z→X
    H(U) = ∀A.(∀B.(B→U)→(B→A)→P(B)→A)→A
    F(U) = ∀A.(H(A)→U→A)→A
    J    = ∀A.(H(A)→A)→A
    M    = ∀A.(∀X.(X→A)→H(X)→A)→A
    N(S) = ∀A.(∀X.(X→S)→H(X)→A)→A

Take S closed. A package observation asks for a type and a bag of
requests to the handler. Each request asks for a hidden type X, a
bag of map uses from X into S, a bag of H(X) inputs, and one
return. The observation has its own result. The handler is allowed
to receive repeated requests.

The contradiction will use a single output of the actual programs.
Its price forces one request. Its three logical tests require two
different requests. The test input which forces this has two
requests of its own. Changing the outer type demand is essential.

### Three tests

Use [C124](../research/claims/C124.md)'s root and incomparable tips.
Predicates must persist from the root to the tips. Each
[menu](../formal/FrontierResearch/LimitedOffers/Menu.lean) allows all
persistent predicates with empty labels. Nonempty labels are singletons.

| Label | Base menu | Additional choice |
| --- | --- | --- |
| 0 | False at the root, true at every tip | None |
| 1 | Constant false or constant true | Just tip (0,false) in the first extension |
| 2 | Constant false or constant true | Just tip (0,false) in the second extension |
| 3 | Each single tip separately | None |

These predicates ignore the term token. A type demand can be a bag
of any size. It is covered only if every label in the bag is
permitted together. In particular a nonempty demand can use the
extra choice of at most one extension. A request with empty
demand can always use the very same assignment in the base menu.

For any type S and fixed assignment, all three tests agree at
each tip. The added choice there can be matched by one of the two
constants. [Tips](../formal/FrontierResearch/LimitedOffers/Tips.lean)
proves this by induction including free variables and nested
universals. A change can occur only at the root.

### One request that changes its answer

At every closed S take an observation z by following the result
path. At each universal ask for 0. Skip every arrow argument. At
the final variable return the leaf y. This [seed](../formal/FrontierResearch/LimitedOffers/Seed.lean)
fails at the root and passes at every tip, for each menu.

For one package request at label i, either 1 or 2, use the following
two inputs. At the map X→S use one argument d and return z. This map
test succeeds at the root exactly when X rejects d there. At H(X)
ask for 0, return y, and give a single handler with hidden label 3.
Demand its first map on d with return d. Skip its other arguments
and return y. At the root the handler has to yield a false answer.
It fails exactly when some single tip can supply that first map.
Thus the [H input](../formal/FrontierResearch/LimitedOffers/Detect.lean)
passes exactly when X accepts d at some tip.

Together these two inputs rule out both constants. Only the added
choice can supply them. At answer 0, a request returning y therefore
fails exactly when its own extra choice is present. Use both
requests at the outer arrow and return y there too. Its false
conclusion forces at least one of the requests to fail. All tip
conclusions hold. The [fork](../formal/FrontierResearch/LimitedOffers/Fork.lean)
passes on either extension and fails on the base. Every visited
universal has nonempty demand, so [C119](../research/claims/C119.md)
gives a unique zero price under its free tariff. This property is
called rigidity.

### Why H cannot gain a success with its argument fixed

Fix a persistent assignment U. If H(U) passes on an extension, it
passes on the base. For any outer answer A on the base use that
same A in the extension. A handler passing on the base must pass
on the extension. Only an added choice for B could present a problem.

Consider the world where the innermost arrow of the handler must
give its answer. Earlier successful maps still pass at this world.
If it is a tip, replace the added B by the matching constant.
At the root replace B by constant false. This weakens the demands
on the two maps. To see why it suffices for the payload P(B),
suppose its type demand is covered on the base. At a tip other than
(0,false) we can supply the whole term argument bag simultaneously,
using a single allowed choice at those labels. The required B
result there is false. Thus no such payload can have passed at
the root on the extension. If there is no covering choice, the
payload passes on the base vacuously. [Handler](../formal/FrontierResearch/LimitedOffers/Handler.lean)
also treats each choice already on the base by keeping it.

Call S stable for these menus if success at S on either extension
implies success on the base, at every token and world. The
[syntax lemma](../formal/FrontierResearch/LimitedOffers/Stable.lean)
gives sufficient conditions. Start positive. Crossing an arrow
domain flips the sign. Variables are allowed at either sign and
universals at positive sign. At positive sign also admit H(U) as
a unit when U passes the positive check. Lifting is permitted.
The lemma proves the reverse implication at negative sign under
a fixed assignment. It covers J, all folds ∀Y.(Hⁿ(Y)→Y)→Y including
n = 0, and closure under the specified products, continuations and
F. The syntax test need not decide stability.

### Where a change has to occur

For an arbitrary token q at N(S) passing an extension and failing
the base, some actual handler request must account for the change.
Either its X demand needs the added choice, or a particular return
of a map in that request passes S on the extension and fails S on
the base at the root. Otherwise every base handler request can be
used on the extension. Keep X, use the map returns just described,
and apply the H lemma at that X. The outer arrow then passes on
the base as well.

[Single](../formal/FrontierResearch/LimitedOffers/Single.lean) proves
this alternative without a hypothesis on the outer demand. When
S is stable the map alternative is impossible. A token passing
both extensions and failing the base must therefore use two
distinct requests. Repeating the same request does not suffice.

### What an open split would give

Apply the [C117 trace theorem](../research/claims/C117.md). For H
use [an empty type demand](../formal/FrontierResearch/LimitedOffers/Layer.lean)
on the outer answer. Give one handler with label 3. It uses only
its first map, skips its argument and asks it to return the token
to be copied. Both remaining results are y. With any label 3
choice available the test agrees with the original at every world.
For necessity choose the outer answer at each world to be the
original test there, independent of the token. For sufficiency
use the enabled choice and persistence of that test. The same
calculation applies to all price sets when 3 is available only
at price zero. For F use the [C126 input](../research/claims/C126.md)
with the same properties.

Either input fails the raw self-comparison allowing no label
comparisons and no leaf comparisons. By C122 the actual output
has an empty type demand everywhere along the result path.
For H, `togetherH` chooses one trace injection before all tokens,
menus, prices and worlds. For F this is already part of C126.
Consequently the rigid fork has a rigid copy with empty outer
demand and the same three tests.

[Price](../formal/FrontierResearch/LimitedOffers/Price.lean) uses
C119 at that copy. Vary the tariff f for the unrestricted outer
answer, leaving all other rates zero. In each request A occurs
only as its return. This uses closedness of S. The tariff must
therefore satisfy, for every integer function f,

    f(outer result) = sum of f(request return) over the bag.

The constant one function forces exactly one request. The indicator
of the outer result forces its return to be that result. This
contradicts the requirement of two requests for stable S. For
general S, [witness](../formal/FrontierResearch/LimitedOffers/Result.lean)
locates the change at S within the single request. This last
description is necessary only.

### Boundary

Replace z in the fork by y and use M itself. The answer A chosen at
0 supplies exactly the same map test. Thus M gains a success on both
extensions. This refutes the proposed stability premise for M.
Since every split preserves these tests, it also excludes M ≤ J
and M ≤ S for every stable S. The open retraction J ≤ M was
[checked earlier](../formal/FrontierResearch/EarlierChoice/Retract.lean).

The next question is whether replacing the selected tip by a
collection of entire stars can distinguish the closed M inside
N(M) from the answer variable inside M. TLCA 17 remains open.
