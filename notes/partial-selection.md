# Can a fixed closed type pass the tests at every depth?

17-RIGID · 14 December 2026 · [Issue 115](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/115) · [Earlier claim](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7715128375) · [Package depth](package-depth.md)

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
