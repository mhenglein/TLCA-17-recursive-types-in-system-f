# Can one result test read the entire carrier judgment?

14 December 2026 · 17-ARBITRARY · A134 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7711567261) · base 25a7909a7297c1909c0d35fa60fbbfa28c694a3c

## Route before implementation

Keep the exact H of C100, the whole-set tests of C128, the selectors, constant outputs Z and result paths of C129. At a closed T use any base policy m. Write J for its test. Copy tokens at T by a type-directed map κ which doubles type labels, maps demand bags pointwise at the domain type and preserves variable tokens literally. At even labels use m on the undoubled label set. Independent of these, give each token x its own odd marker c(x). Allow all incomplete marker sets. If all markers occur require the candidate X to admit at least one set S failing J. The definition uses J only in the original policy. Check that for every type and assignment, passage at the double of a whole set is equivalent to the original test. In particular all choices at the empty label set are free. Check that no unrepresented token can cause interference at arrows.

For each pair x,y use the input p(x,y) with empty answer guard, one handler demand and result the leaf a(x) with private head for x. The demand requires marker c(x) and returns a(x). Of the three arguments it reads only the first, asking for κ(y) at singleton x. The family p(x,x) should fail H. For an answer missing at least one a(x), test with the handler containing all these demands. An output containing every leaf would require the full marker set and a first map sending a bad S to a set covering κ[S]. Every deletion of one slot passes using a proper marker set and the least candidate. Also try every set of pairs i→Y together with identity outside a bad S, for any passing Y. The principal candidate of subsets of S at the full marker set should justify this.

Assume the open split e,d and use any actual selector f to retain just Z and q(x)=f(p(x,x)). On any failing result test D every q(x) must return its own token b(x), absent from the other returns including Z. Put

    Φ(Y) = {x | D on e({p(i,y) | any i, y in Y}) returns b(x)}.

Use the actual encoder on the right, including all its other outputs. This operation contains Y. If Φ(Y) fails but Y passes, add all identity slots outside Φ(Y) to that encoder input. The added slots should supply every remaining return, contradicting that the enlarged input passes H. Test whether this forces every bad set, including limits of good fragments, to be reflected on a proper domain of T. The marker menu knows J. A claim reducing J to the legality of that test alone could therefore be circular.

Check the two actual recovery examples, the first-map-free variation, dependence on the assignment and the roles of Z and of mixed uses of the input. In particular check whether a drive opening all children at just one common answer can satisfy this condition.

### A sharper test before analyzing the demands

Independent examination suggests a stronger conclusion. For general matrices of allowed pairs, failure should mean existence of one choice preserving bad sets. A single legal result path failing on the diagonal must then recover arbitrary partial functions on specially guarded child tokens. Use a base policy admitting at a singleton label exactly the test of having at most one token. Give a child the same singleton label on its entire result path and no term demands there. This should make the child collection pass exactly if it is single-valued in the guard. Take any two different entries in this test, whether they differ in guard or terminal.

Suppose the four outputs of the selected traces at the four crossed pairs have the sum of their two diagonal demand bags equal to the sum of their two other bags at **each** arrow on the result path. Fitting both diagonals then fits both crossed pairs. Terminal equality remains an issue because their heads alone are fixed. Try C119, charging every unrestricted variable on the result path the indicator of the same token. The four bills cancel the costs at the domains. This would imply equality at the terminal within each row. Prove that one domain must break the equality. With a C120 relabelling of a single trace try to force a single demand sensitive to both coordinates.

## Result

[C130](../research/claims/C130.md) gives one observation defined using **only the carrier type T and the selected encoder traces**, before any choice of policy. On every set Y it reads back a superset of Y with exactly the same verdict as Y under **every** carrier test. On the guarded partial functions below it reads the graph exactly among guarded tokens. It also forces dependence on both coordinates within **one** proper argument demand, even for a change of child guard alone. Lean checks the claims through the joint dependence argument. TLCA 17 remains open.

Let H(U)=∀A.(∀X.(X→U)→(X→A)→P(X)→A)→A, with P(X)=∀B.B→X. Use closed e,d with H(T) ≤ T on a free variable. The full open law gives this split with the specified constructor and [C100 decoder](carrier-amplification.md). Fix any selector f of C117 traces, one for each source token. Continue with the C128 downward closed tests and C129 thinning. Write J for the interpretation of T in a base policy m, which is arbitrary.

### An independent copy of every test

[Copy](../formal/FrontierResearch/ChildChoices/Copy.lean) implements κ at each type. At a variable leave the token alone. Rebuild a term slot with the demand bag copied at its domain and the result copied at the codomain. Rebuild a universal with each demanded label doubled and the result copied at its body. Halving at the same positions gives a left inverse. The copy is type-directed even on raw tokens.

At any label set L require m to permit X at {n | 2n∈L}. Fix an injective numbering h of nodes. If L contains every 2h(x)+1, require in addition K(X). Other odd labels do nothing. All candidates are available at the empty set. At [every type and assignment](../formal/FrontierResearch/ChildChoices/Menu.lean) the verdict in this policy on κ[S] equals the base verdict on S. At a universal use just the doubled labels to realize every old choice. At an arrow any test argument y projects back by inverse image under the domain copy. Its forward image lies inside y so it passes. Conversely the copy of any original argument projects back exactly. This proves both directions before choosing K. In particular there is no definition of one test in terms of itself.

### A criterion on arbitrary matrices

Let B be any relation on nodes. Use the set of [tokens](../formal/FrontierResearch/ChildChoices/Matrix.lean) p(x,y) of the plan for all B(x,y). In slot notation these are

    a(x)   = leaf h(x)
    G(x,y) = ρ{2h(x)+1} [ [x]κ(y) ] _ _ a(x)
    p(x,y) = ρ∅ [G(x,y)] a(x).

Here underscores are empty term demands and brackets stand for singleton bags. Write P(B) for the whole set. With arbitrary K, [passage at H(T)](../formal/FrontierResearch/ChildChoices/Selection.lean) is equivalent to

    for every total r with B(x,r(x)) for all x,
    some X satisfying K carries each of its sets S to a passing set r[S] of J.

For necessity suppose a particular r has no such X. Use the answer admitting sets missing some a(x). The handler consisting of G(x,r(x)) for all x is legal. To return all these leaves requires all markers, hence K(X), and a first map on every S passing X whose replies contain κ[r[S]]. This would give the forbidden X. Yet P(B) on this handler returns all the leaves.

For sufficiency take any legal handler. A row is active when it enables a gate in that row belonging to B. If some row is inactive, use just the markers for active rows and the least candidate. Supply a first map with every enabled request. It returns nothing on the empty set, the only allowed argument. If all are active, choose one enabled entry in each row and take the X from the criterion. Use just its selected requests in the first map. On S this produces κ[r[S]]. In either case supply empty values for the other two arguments. That one call covers the entire set of required leaves. The case of an empty row thus needs no total selection.

Now take K(X) to mean that X admits some set failing J. A candidate of all subsets of that set suffices. Hence [failure](../formal/FrontierResearch/ChildChoices/Reflect.lean) means precisely

    there exists a total r in B such that for every S,
    failure of S at J implies failure of r[S] at J.

By typing and the open inverse this equivalence holds for the actual encoding e(P(B)) tested at T in the new policy. It also holds for just Z∪f[P(B)], where Z consists of the zero-input outputs of e, by C129. The identity matrix fails, but deleting any one row restores passage. The marker policy in **this** criterion refers to J.

### A single observation independent of the policy

Put q(x,y)=f(p(x,y)). Take any failing [result test](../formal/FrontierResearch/ChildChoices/Drive.lean) on Z and the diagonal q(x,x). It fixes legal argument sets and label sets along the result path of T, ending in a candidate R. A token that fits all demands returns its uniquely projected terminal, denoted b(q). Each q(x,x) is enabled and has its own return bₓ absent even from the actual encoding after row x is deleted. Otherwise failure would persist on an input that passes. C122 with no label comparisons fixes the head of q(x,y) at h(x) and forces all of its result-path type demands to be empty.

If the same test on the actual e(P(B)) returns every bₓ, it covers all the failing returns, including those from Z. Therefore B must have the total selection in the failure criterion. This [argument](../formal/FrontierResearch/ChildChoices/Cover.lean) uses all outputs of the encoder, including ones that consume several input tokens.

Now form the [canonical observation](../formal/FrontierResearch/ChildChoices/Canonical.lean). At each arrow on the result path supply the union of the demands there of all diagonal q(x,x). At each universal use the empty label set. The chosen arguments are subsets of those in every failing test. Downward closure keeps them legal, and the original assigned candidates are still allowed at the empty labels. All the diagonal tokens remain enabled. Constants may disappear. Failure of this smaller test is **not** needed. Every return seen by it was seen by the original test. The terminal map b depends only on T.

This proves a uniform necessary condition. If the canonical observation on e(P(B)) returns all bₓ, then for **each** m there is a total selection in B preserving failures of J. The selection can depend on m. Neither the observation nor B has to refer to a carrier test.

For Y an arbitrary set of nodes define

    Φ(Y) = {x | the canonical observation on e(P(Nodes × Y)) returns bₓ}.

This includes Y by the diagonal traces and is empty at ∅ by the deletion property. For all base policies, Φ(Y) passes J exactly when Y passes J. To see the hard direction suppose Y passes and S=Φ(Y) fails. To the matrix Nodes × Y add identity pairs outside S. Monotonicity preserves every return already obtained, and the added pairs supply all remaining bₓ. Yet every selection in this matrix sends S into Y, which passes. This is impossible. The proof of preservation uses auxiliary policies built from J, but the formula for Φ itself is fixed before any policy or input Y is given.

### The exact information in proper arguments

Write L(i,z) for the token that skips all arrows along the result path of T, requires singleton i at each universal on the path and ends in z. At the [signal policy](../formal/FrontierResearch/ChildChoices/Signals.lean) permit every candidate at the empty set and only the candidate admitting sets of size at most one at each singleton label. No other choices are available. A family {L(i,z) | D(i,z)} passes exactly when D is a partial function. The first universal selects one guard. For this guard the remaining term slots are empty and every subsequent active universal chooses the same candidate. At the terminal variable closedness ensures it is this candidate.

Thus among L tokens the [readback](../formal/FrontierResearch/ChildChoices/Identity.lean) of a partial function is precisely its graph. Indeed a wrong entry would conflict with the correct one already present. For a missing entry first add a different reply at that guard. The enlarged set still passes, and monotonicity would retain the wrong entry. This works also on each original failing observation with its larger arguments.

Take different entries p=L(i,z), r=L(j,w). At **some** arrow on the result path of T, let A(x,y) be the demand bag there in q(x,y). Then

    A(p,p) + A(r,r) ≠ A(p,r) + A(r,p).

Otherwise every argument of the failing observation enables the crossed requests too, since it enables all diagonal demands. The type demands are empty. It remains to rule out a different terminal token in the same row.

In the [free C119 tariff](../formal/FrontierResearch/ChildChoices/Cost.lean) each of these four input tokens is rigid. Its requested child is fully guarded, the first map reads a zero-priced point, and the handler and outer return have the same token at the unrestricted answer. Testing first with the zero-price assignment and then with arbitrary assignments shows the only price is zero. Trace transport makes all four outputs rigid. Reprice every result-path binder by the same integer function g, using standard plans in all domains. Each bill is still zero. The bill equals g at the terminal minus a sum of weights on the demand bags. Within a given arrow the same weight function is used at all four corners. The supposed bag equalities therefore [give](../formal/FrontierResearch/ChildChoices/Balance.lean)

    g(b(q(p,p))) + g(b(q(r,r))) = g(b(q(p,r))) + g(b(q(r,p))).

The heads in distinct rows are different. The indicator of b(q(p,p)) forces b(q(p,r)) to equal that token. But then just the single child r could supply the return for p, contrary to exact membership for a one-entry partial function. This proves the [inequality](../formal/FrontierResearch/ChildChoices/Square.lean), ruling out additive separation of the demands into row and column contributions.

Finally use one [generic sample](../formal/FrontierResearch/ChildChoices/Maps.lean) with row argument L(0,leaf 0), handler marker 1, child L(2,leaf 2) and both answers leaf 1. Take any actual trace on it. Substitute row coordinates into the primitives numbered 0, the row's marker and answer into those numbered 1 and column coordinates into those numbered 2. Use the doubled guard for the child. Other names and labels are sent to zero. C120 transports the trace, and a single global selector can realize these outputs at all pairs of keys (i,n) denoting L(i,leaf n). Distinct key pairs give distinct sources.

For any two different keys there must be [one demand token](../formal/FrontierResearch/ChildChoices/Joint.lean) in a bag on the result path of that original trace which changes along at least one row edge and at least one column edge of their square. Otherwise each demand contributes identical singleton sums on both sides. Adding these equalities gives the rejected equality at every domain. In particular take two different guards with the same terminal leaf. In the column coordinate **only the child type label changes**. A different demand may witness different key pairs.

### Limits

The verdict for all sets concerns the readback, including the last test of equality with bₓ. The proper domain result is a dependence statement. These conclusions do not imply that a single proper subtype interprets the entire carrier. A binding of type variables supplied along the path can still vary by policy. An observation that has been trimmed might no longer fail. Furthermore Φ is a semantic operation on sets of tokens using the actual encoder and the chosen traces. There is no supplied System F term for the entire operation.

The actual [reader controls](../formal/FrontierResearch/ChildChoices/Results.lean) retain exact recovery and test transfer on these matrices at their own source types, with their own iteration laws. Removing the first map from the diagonal gates makes the proposed handler illegal. At the full markers one can admit the subsets of a forbidden singleton leaf, supply empty arguments and obtain every private answer. As an ordinary check on the joint dependence requirement, the identity split of H(U) into itself puts the entire mixed gate in one demand. The target there is H(U), while the child has type U. No matching recursive type follows.

Can the entire test be carried through **one** proper argument, possibly under some fixed interpretations of its free variables, without giving that argument the carrier judgment as an extra parameter?
