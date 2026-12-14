# Review of prices on families of traces

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7709961310) · [Argument](../notes/family-prices.md) · [Checks](../results/family-prices/checks.md)

**Verdict.** The quantitative restriction applies to every closed
finite T under the full H computation. The Church example meets it
without solving the open equation. This is internal review with two
independent read-only readers. TLCA 17 remains open.

## Source and premise

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf)
asks for the recursive types of 1987. Compare the
[Mendler rule](../sources/mendler.md) and the
[approved formulation](../research/problem.md).
H is positive. Its carrier occurrence passes two arrow domains.
The types in [required](../formal/FrontierResearch/FamilyPrices/Result.lean)
use the actual
[recursion type](../formal/FrontierResearch/Interaction/Live.lean)
and [open law](../formal/FrontierResearch/Algebra/Law.lean).
The imported C100 specialization gives the split with the same e.
No implication from an iterator alone or from a solution for P alone
is used. A split on one body would itself be insufficient for a
positive solution.

## Quantifiers, counting and repairs

* The comparison uses one pair of terms across all webs and all
  tuple choices. The unpriced partners have independent input bags.
  An empty grid allows arbitrary prices for a marked input. An empty
  distinguished input costs exactly zero. These are different cases
  of [compare](../formal/FrontierResearch/FamilyPrices/Trace.lean).
  All type substitutions are covered. At the continuation the
  converse requires the single distinguished request.
* The first reader checked the depth and counting statements.
  Covered provides one paid forest observation per depth and both
  typing judgments. The local order calculation uses the typings.
  Rank uniqueness uses coverage. Payment requires nonempty label
  bags only on the distinguished side. The general result permits
  arbitrary partner labels. The repeated example uses empty ones.
  The finite exception list depends on t,e,d,k. Its length alone
  gives no upper bound on the largest exceptional depth.
* The reader identified that the initial statement concluded Large
  and had only one direction connecting it to failure of boundedness.
  [BothWays](../formal/FrontierResearch/FamilyPrices/Path.lean)
  now proves the equivalence. The reader rechecked both directions,
  weakening and extraction of one path using finiteness of the
  syntax. Neither the invocation nor the argument chosen in a bag
  is fixed across depths. The binder path may depend on the sequence.
* The numeric bound from the named iteration uses a separate argument.
  The choice of color changes with i. At one fixed pair of tokens
  all the resulting singleton price sets differ. The book covers all
  of them under the same proposed bound.

## Controls and failure cases

The second reader checked the argument exchange, the de Bruijn indices
in the Church programs and both directions of the table construction.
The two swap programs are different. Their prescribed entries cannot
belong to a common typed encoder. This does not exclude other prescribed
outputs. The Joint and Binary controls use their actual body types.

In the Church programs, extract has a reference to the enclosing
algebra. The action composes the five moves B,D,B,D,C, reversing the
two domains. The multiset induction covers repetitions and empty bags.
The condition allAt ranges over first-map child results in every
requested handler. It imposes no condition on other subtrees. The
injection outside this domain has no asserted trace. The first
version of put fixed the result address to its input. That was too
weak to test a collision. The stronger putAt keeps the singleton
input unchanged while choosing the output address independently.
The earlier put follows by specialization.

**Disputed implication.** The second reader correctly distinguished
one table collision from two traces and cautioned against inferring
an open contradiction from encoder entries alone. The collision here
includes decoder evidence for one of the entries. In this case
[C117 costOnly](../formal/FrontierResearch/ExactResources/One.lean)
settles the point directly. Under an open inverse the second input
multiset at the traced output must equal the first. The singleton
map is injective. The final example in the
[audit](../results/family-prices/Audit.lean) checks this argument
for these programs without invoking the C124 exclusion. It uses
only the collision, typing, closed types and C117. No claim is made
about every output at this input.

For the stronger result on **all** typed pairs at J, the reader checked
the specified external input and universal output quantifier in
[noTrace](../formal/FrontierResearch/FamilyPrices/Boundary.lean).
It uses the existing C124 tests. No assumption of a global inverse
enters this local statement. None of the above proves that every
candidate carrier has the same obstruction.
