# One term forces infinitely many numeral rows

13 December 2026 · 17-V · [issue 22](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/22) · base 43037cd · proof outline

## Statement to test

Let N = ∀B. (B → B) → B → B. Let J = λn:N. n[P(N)]. This is a closed System F term. It has type N → (P(N) → P(N)) → P(N) → P(N).

Take the four-coordinate interpretation of the paper. Assume that tag 0 admits M and each of tags 1 and 2 admits at least one candidate. For a pair of values use the four entries (x,y,x,y). Write S(x,y) for the resulting relation at N with free variables initially assigned M. If J passes its type in this interpretation, then S has infinitely many rows. It suffices to prove this under the displayed hypotheses. No requirement that every candidate is binary or has finite rows. No closure of the policy under type applications.

This would prevent extending the method of [A021](rectangles.md) to all of System F while keeping finitely many rows at every type, even with just one fixed closed type argument added to the fragment. A failure of the method does not answer the original embedding question.

## Argument

1. Every numeral is related to itself by iteration. Zero and one are unrelated. At tag zero use M, a constant function returning H and the bottom initial input. This produces bottom and H.
2. Represent a pair (a,b) of values by a semantic P(N) value which ignores its term argument, returns a at tag 1, b at tag 2 and bottom elsewhere. Construct it by taking the union of two guarded functions. Such a tuple is related whenever each component is related. Every related P(N) tuple yields two related N tuples by testing at the two tags with bottom arguments.
3. The ordinary successor on Church numerals is related to itself, directly from the universal and arrow tests. It works on every related input, whether a numeral or not. Define an endomorphism of the semantic P(N) relation by reading the two tags and packing the second response followed by the successor of the first. Prove closure in the raw model and preservation of the relation for arbitrary inputs. No definability of the packing by System F terms is assumed.
4. Starting at the pair (0,0), iteration gives (0,1), (1,1), (1,2), (2,2) and so on. The two components after i steps are the floor and ceiling of i/2.
5. If J passes, apply it to two related numerals. Feed the endomorphism and initial pair as arguments. Reading the two responses gives related floors and related ceilings. Induct on the larger numeral to prove equality. The distinct rows now follow from the diagonal tests. This uses validity of a specific type application, without postulating the full typing theorem.

## Controls and implications

Check typing of J and its exact interpretation at the default tag. Check the step on non-numerals, dependence on the available tag choices, handling of a pair with equal floors, the arithmetic base case and the negative result at every bound in A021. The contradiction concerns a finite-row model of all terms. No condition is asserted on a program merely because it happens to use a Church numeral.
