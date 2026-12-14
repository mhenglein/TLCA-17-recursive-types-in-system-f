# Can a fixed closed type pass the tests at every depth?

17-RIGID · 14 December 2026 · [Issue 115](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/115) · [Earlier claim](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7715128375) · [Package depth](package-depth.md)

## Result

**Yes.** One fixed finite closed type meets the [C151](../research/claims/C151.md)
observation condition at every height. It lies outside **every**
finite tower bound of that claim. This answers the observation
question in [#115](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/115) and the requested
escape test in [#109](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/109).

Use the following types with fresh bound variables. Write A ≤ B
for recovery of a free variable of A by two closed typed System F
maps via B under βη conversion. Use N, M, J, F and B(k,T) as in
[package depth](package-depth.md#result).

    E = ∀Z.Z
    W(Y) = ∀X. ((X→E)→Y) → ((Y→X)→Y) → Y
    V = ∀Y. W(Y) → (∀Z.Z→Y) → Y
    S + T = ∀Y.(S→Y)→(T→Y)→Y
    R = F(N(J) + V)

The first example V has a rigid gap above **any** earlier frame.
The larger example R has, at every height including zero, a rigid
gap with empty type demands on its entire result path. Here a gap
is a token passing tests 4 and 5 and failing test 0. Rigidity
means it admits exactly zero cost at the zero tariff. The tokens
can vary with height. Neither V nor R is below B(k,T) for any k
and T ≤ M.

There is an additional [exclusion for V](../formal/FrontierResearch/PartialSelection/Cost.lean).
It does not permit D(V) ≤ V for D(X) = F(N(X)), so V admits no full
rule for D. For R we have neither a split nor an exclusion here.
A single pair of programs would have to carry all input observations,
including the auxiliary comparisons, at once. [#108](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108)
asks what that adds. The [main question](../research/problem.md)
remains open.

[Lean endpoints](../formal/FrontierResearch/PartialSelection/Result.lean) · [Review](../reviews/partial-selection.md) · [Checks](../results/partial-selection/checks.md)

## Plan before implementation

Test whether the necessary condition Unbounded in the previous
proof already contradicts finite syntax. Try to give an exact
counterexample using the same type at every height.

At every successor, test 0 permits either no copies or every copy
at offset 0 and offset 1. At one offset test 4 or 5 also permits
a nonempty proper selection. Use Y at offset 3 as a predicate
false here and true strictly later. With E = ∀Z.Z consider

    W(Y) = ∀X. ((X→E)→Y) → ((Y→X)→Y) → Y
    V = ∀Y. W(Y) → (∀Z.Z→Y) → Y

Choose a fresh label for E so the interpretation offers the empty
predicate. Request W twice with label offsets 0 and 1. With the
chosen Y, the two arguments detect nonempty and proper at the root.
W should fail exactly for a new nonempty proper option. The final
input, requested at offset 2, must handle arbitrary later Y. Check
the root and all future points separately. All quantified demands
are labelled so rigidity should follow directly.

For height zero use the earlier gap at N(J). Join it and V into
one closed type with the two introductions of a Church sum. Check
the induced observations directly for arbitrary frames and for
zero prices. Surround the sum with F to clear the result path.
Check the distinct quantifiers on heights, tokens and programs.
This would answer only the necessary condition, leaving open the
search for a split or a stronger obstruction.

## Additional test for the escaping type

[Issue 109](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/109) asks whether a type outside all finite towers could meet the D conditions. Before relying on the simpler V, test its prices. Below its outer binder every quantifier in V is negative. For an empty result path and zero term rates, nonnegative label rates should therefore give a nonnegative bill. A single label at the outer binder of N(V) costs −1. The F observation can copy it for label 3 at price zero. Check whether both prices survive the split. Stop if another positive binder, the empty-demand price or the F support invalidates the calculation. Treat the larger type for all heights separately.

## Detecting the new selection

At a successor frame let t be the previous cutoff. Use the
[observation](../formal/FrontierResearch/PartialSelection/Gate.lean)
at V with label t+3 on Y. This fixes Y to be false at the new root
and true on all three later copies. For any predicate U, a single
request at U→Y succeeds at the root exactly when the input token
fails there. Later conclusions already hold. This gives a
[negation test](../formal/FrontierResearch/PartialSelection/Pair.lean).

For a selection C of copies, X holds exactly on the selected ones.
Use label t+4 at E. The available false predicate makes its token
fail everywhere. Thus X→E tests that C is empty. Similarly Y→X
tests that C contains every copy. The two arguments inside W(Y)
negate these tests. A request at W(Y) succeeds at the root exactly
when each permitted C at its label is empty or full. In detail,

| C | X→E | Y→X | Both negations pass | Inner result at W |
| --- | --- | --- | --- | --- |
| Empty | yes | no | no | passes |
| Full | no | yes | no | passes |
| Both test 4 copies | no | no | yes | fails |

Ask for W twice, at t and t+1. At test 0 both requests pass. At
test 4 the first fails and at test 5 the second fails. For the
last argument of V use t+2. At the root, each available Z selects
a single copy and hence is false at the root, while Y holds later.
This argument therefore passes at test 0, making the outer return
fail. Under either change one W premise is already missing at
the root.

A later choice of Y is arbitrary. At any later world, t+2 permits
the true predicate for Z. Thus the last argument itself forces
the required Y return there. This checks the [later cases](../formal/FrontierResearch/PartialSelection/Boundary.lean)
even when an arrow moves away from the root before checking its
input. All visited universal demands are nonempty, so the guarded
price theorem gives rigidity. Importantly this reasoning does not
use the inner test on **any** copy. The extra option itself gives
the detection at each successor.

At height k+1, B(k,T) is stable if T ≤ M. If V ≤ B(k,T),
the V gap at that height would be impossible by transport. This
already proves [escape](../formal/FrontierResearch/PartialSelection/Escape.lean)
for V. It does not give the height-zero case or the empty path.

## Adding the first frame and clearing the result path

The starting frame cannot be handled by the same table. Its old
options include proper nonempty selections. Use the previous
[gap for N(J)](package-depth.md#lower-bound) there. At the Church
sum request just the left branch for that height and just the
right branch at higher levels.

For either branch, if its observation passes at the root then
persistence supplies it at every later application of the handler.
Conversely, choose as answer at each world the truth of the tested
observation there, constant across return tokens. This is a
permitted persistent predicate at the empty label demand. The
chosen request therefore [reads exactly the branch](../formal/FrontierResearch/PartialSelection/Join.lean).
At each integer cost the same argument uses the set of all prices
of the branch as the answer. The unused input contributes zero.
This [preserves rigidity](../formal/FrontierResearch/PartialSelection/Injection.lean).

Use the existing F observation that silently supplies its H input
and reads the sum token. The type demands along its result path
are empty. Its price and truth agree with the sum token. Thus R
satisfies the exact all-heights requirement, with no hypothesis
of an encoder, decoder or recursor. Apply C151's exclusion at
height k for each proposed upper tower B(k,T).

## Testing V against the actual split requirement

Give label 1 price one, all other labels and all term tokens price
zero. The N(V) observation requesting label 1 and ignoring the field
has price −1. The outer F observation preserves this price because
its supporting label 3 costs zero. A split must therefore give a
rigid observation at V with empty result path and the same price.

In a standard price assignment arrow domains reverse sign and a
universal subtracts the price of its demanded labels. Every
universal in V except its outer binder is negative. Along the
result path the outer demand costs zero. The [sign induction](../formal/FrontierResearch/PartialSelection/Sign.lean)
therefore gives a nonnegative total, contradicting −1. The proof
also applies to any type whose positive universal binders all lie
on its result path. R has additional positive universal binders
inside its arguments, so this last inference does not apply to R.
