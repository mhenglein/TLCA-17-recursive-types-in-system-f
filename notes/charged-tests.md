# Can a simulated answer also pay for its demands?

14 December 2026 · 17-ARBITRARY · A123 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7704573255) · base f55df004146f3e56a0ee8ebcbe61b8f0c5d079c1

## Route before implementation

Keep [C117](../research/claims/C117.md)'s interpretation of terms. Fix **any** commutative monoid R. Permit arbitrary pairs of relations L on type tokens and costs and P on term tokens and costs. Require that with the empty L every P is permitted. Assign type variables such relations P. At a function token with demand bag k and result z, accept cost r if for every supply of k by the domain at total cost u, z is accepted by the codomain at r+u. At a universal require this for every permitted L,P where the supply is by L and the body is evaluated at P.

Prove typing by offering the entire domain relation to an abstraction and each permitted L to a type abstraction. Use the C117 naturality law to recover a table entry at cost zero in every R. From each actual trace (p,q) show equality of the two sets of costs for S at p and T at q. For the reverse direction the other decoder demands must all be available at *zero* cost. Derive the H requirement and check the same statement for the two disputed controls at their own recovery bodies.

### Falsification target

A candidate simulation from an independent analysis can express arbitrary Boolean tests using

    B(Y) = ∀X.X→(X→Y)→Y
    U(Y) = B(Y)→(B(Y)→Y)→Y→Y
    V    = ∀Y.U(Y)→Y.

Use p, the source token, as the outer Y result. With Y(p) false, the first two slots of U can test negative and positive literals about existence of a permitted pair with prescribed finitely many answers. One U token per clause in disjunctive normal form then tests the negation of that clause. Put their bag C in the demand for U. An extra U demand with no literals, result p and Y demand [p]+C is always true in the Boolean tests. It cancels the weight of C in every grading.

Check this candidate carefully. Can any nontrivial instance work on costs? A direct test should pay for the padding demand separately, including the Y colour assigned to each whole clause code. Try a source token just testing a private bit, and choose a cost menu with no way to supply this padding while the source still has a genuine restriction. Then try to exclude every padding of the displayed form, or find a simulation surviving that stronger test. It is crucial to distinguish a map of tests from one supplied by a program.

### Toward arbitrary carriers

Every alleged H split must now preserve all such tests for a common sequence of tokens, with independent private type and term prices. Look for a limitation on the use of auxiliary colours at an unguarded universal in simulating ever longer compositions. In particular test the continuation example of C118 before attributing too much to a charge. Even a separation from all the previous Boolean and grading invariants does not by itself settle the original question.

### Further route before the price calculation

There is a stronger structural consequence. Take integers as the cost group. Use a single private pair covering all type tokens, along with every term relation at the empty type argument. At each leaf charge its token an arbitrary integer, at each arrow subtract the total charge of the demanded tokens from the result, and at each guarded universal subtract the total type demand price from the body at the private term tariff. At each **unguarded** universal allow an arbitrary new term tariff instead. Try to prove that this calculation gives a translation of the entire answer set from the zero private tariff to the chosen one. The unguarded case uses a bijective change of the quantified relation, even if some of its cost sets are empty. The final selected tariff there should be independent of the one used for every other test.

A source observation with no unguarded choices has just one possible price under singleton tariffs. Thus every typed transport of it must give this price for **all** the calculations on the target, including arbitrary local changes of unguarded tariffs. This could force exact cancellation at individual tokens and reject the padding strategy without a direct quantification over all its clauses. Check what the constraint says on a sequence of paired observations and on the continuation control.
