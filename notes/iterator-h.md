# Full recursion at the standard iterator type for H

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7706255787) · Base `ba6946c62218a08819a0ed4b24407d47b4afc8ae`

## Proposed route before formalization

Take H(X) = ∀B.(∀Z.(Z→X)→(Z→B)→P(Z)→B)→B with P(Z) = ∀D.D→Z.
Put S(X,B) = ∀Z.(Z→X)→(Z→B)→P(Z)→B, K(A) = ∀X.(X→A)→H(X)→A,
and M = ∀A.K(A)→A from [C109](../research/claims/C109.md).
Can *any* closed constructor and full recursor at M implement the
open law? Try arbitrary constructor and step domains. The original
constructor computes the iterator equation and fails full recursion.
No arbitrary-program exclusion at this type follows from that alone.

Use [C095](../research/claims/C095.md) and [C097](../research/claims/C097.md).
Force every permitted relation at M to contain the actual pair of
constructor values at bottom with legal lower values, or a probe. The
probe at index j fails at every lower partner by testing at a private
label against one fixed lower handler k. It passes in a second
interpretation which requires an extra lower test excluding k. M is
rigid. The probe lets us type the actual constructor in this second
interpretation. To exclude all recursors, transfer each old K(A) handler
to the second interpretation after choosing j above its exceptional
rows. Use identity on the probe and the recursive call on the actual pair.

At a private answer give k the bottom-only predicate. It may read its
H(X) input at the exceptional lower code 1 and apply its X→A argument
to the returned child. Ordinary lower typing supplies the expected
result. In the extra lower test at that answer the first predicate is
total and the second bottom-only. Use separate X predicates and a
payload replying only at code 1. The extra lower relation forces the
two hidden answer predicates to coincide there, so the payload can
answer from the first test alone.

Reserve even rows for private choices, with all other rows eventually
equal to the primary predicate. At X give the first handler test a
modified column. For an ordinary tag put the extra lower predicate at
one unused odd row after both A and X have stabilized. For a private
tag leave the column unchanged. Map and H arguments pass this row by
their extra lower tests. The map carries both extra tests on its input
when needed. For an old S(X,B) lift the choice B back to the new policy.
At an ordinary tag use total as extra lower predicate, and the old odd
row as the refined predicate. Free the odd row in the new B column.
At a private tag keep B's column, using total only at the chosen j for
the extra lower test. Test S in the refinement on the intersection of
the two Z choices. P(Z) works on this intersection because its replies
are tested with all input graphs. Lift a new Z to the old S by putting
the intersection of its extra predicates on the unused row when
permitted. Check every actual choice, including compounds filling M.
Failures of this transfer are a possible counterexample to the method.

Check positive iteration, the failed local comparison, imports, both open
equations, axiom coverage, clean replay, independent review and current
main. Keep the [source problem](../research/problem.md) separate from
this one carrier.
