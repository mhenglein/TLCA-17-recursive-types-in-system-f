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

## Result

[C119](../research/claims/C119.md) establishes transport of **all** admissible costs for the same trace. It supplies a signed count for the same sequence of actual encoder outputs as C118. It also rules out the proposed padded simulation on rigid inputs on a concrete web. Below the interpretation, price theorem, contrast and controls with actual programs are checked in Lean. The general Boolean compilation and two simulations without programs are ordinary arguments.

### The price sets that a trace preserves

Use the slots and finite bags of [C117](exact-resources.md). A [menu](../formal/FrontierResearch/ChargedTests/Menu.lean) permits pairs (L,P) of cost relations on type and term tokens respectively. With empty L allow every P. Each type is assigned a set of prices at each term token. For sets A,B of costs write

    A ⊸ B = { r | for all a in A, r+a belongs to B }.

A demand bag has as its cost set the sums of choices from the price sets of its individual entries, with the empty bag priced at zero alone. At an arrow take this set for the domain demands and apply ⊸ with the result's cost set on the right. At ∀X take the intersection over all permitted pairs. The left argument of ⊸ is then the cost set for the type demands in L, and the right argument is the cost set for the body with X given by P. No cancellation, order or inverses are required on the cost monoid.

[Typing](../formal/FrontierResearch/ChargedTests/Typing.lean) holds for the original term interpretation. At a term abstraction offer the entire permitted domain relation. At a type abstraction offer L for the chosen pair. Application adds the supplied costs, and compound instantiation uses the empty relation on type tokens, which can be paired with the interpretation of any type. Naturality along the change that maps every cost to zero gives any program table entry at zero cost in this monoid.

For a trace (p,q) of e:S→T and d:T→S, e has a table entry producing q on demand [p]. Thus every price of p at S is a price of q at T. The table entry of d producing p asks for q and some additional demands supplied by e at total **input bag** zero. Each of these uses the empty input, by the zero sum property of finite bags. Consequently each is priced at zero in the new monoid by typing e. This gives the [reverse direction](../formal/FrontierResearch/ChargedTests/Transport.lean) at any price of q. The trace is fixed before choosing the monoid and menu. Even the forward implication constrains the encoder alone.

### A signed count at each binder

Take integer costs. In addition to the empty choice with arbitrary relation, offer one private pair assigning every token of either sort just one price. At the base tariff all prices in that pair are zero. Call a test rigid when its answer at the base tariff is exactly the singleton {0}. [Balance](../formal/FrontierResearch/ChargedTests/Balance.lean) proves rigidity of every closed test with nonempty demands at every visited universal. Some tests with unrestricted binders are rigid as well.

Compute [a bill](../formal/FrontierResearch/ChargedTests/Rates.lean) for any new private tariffs. At a leaf charge the term price given to its token by its binder. At an arrow use the bill at the result minus the sum of all domain bills, counting repetitions. At a universal with nonempty demands use the private term tariff at its bound variable and subtract the private price of the type demands from the body bill. At a universal with empty demand choose **any** term tariff instead. The plan of such choices can differ between domain tokens at the same arrow. Equal repeated tokens there have the same plan.

The new answer is the old set translated by the calculated bill. The [translation proof](../formal/FrontierResearch/ChargedTests/Translation.lean) uses the exact shift of a multiset supply. At an unrestricted binder the choice of the new tariff simply reindexes the quantified relation by a bijective translation at each token. The quantifier runs over all relations because the type demand is empty. This argument includes empty and infinite price sets.

For a rigid source every plan on either side of the trace therefore computes the same number. In particular one can vary the tariff at an unrestricted binder alone to count the relative signs of occurrences of just one token there. Cancellation has to hold at that very token. A fixed arrow demand repeated finitely many times contributes its multiplicity. Integer prices allow both signs.

### All earlier markers on an actual trace

Take the [sequence of C118](marked-observations.md#a-test-of-all-intervening-markers) with its distinguished tokens aᵢ. Use zero type prices and any function v on term tokens as the private term tariff. For a split H(T) ≤ T, [the n-th token at T](../formal/FrontierResearch/ChargedTests/Chain.lean) has as its price set the singleton containing

    v(a₀) − v(a₁) + v(a₂) − … − v(a₂ₙ₋₁) + v(a₂ₙ).

Indeed, each of the two arrows with one demand subtracts the demanded price from the result. The skipped arguments have zero price. Setting v to zero gives rigidity. Every plan of unrestricted prices has to compute the displayed alternating sum, including when v distinguishes just one token. [Result](../formal/FrontierResearch/ChargedTests/Result.lean) uses the same injection for the switch test, these counts and all cost sets, and applies C100 to the full law. The Joint and Binary recovery splits and the very trace of the C118 continuation retraction satisfy the price-set test on their own types.

## What Boolean answers alone permit

This is an ordinary argument for the type V in the plan. Fix any closed source type S. At any token p its uncharged test can be expanded into a finite Boolean formula F in atoms E(k,A,D). Such an atom says some permitted pair (L,P) covers the type bag k in L and accepts the finite list A while denying the finite list D in P. The same formula works for every policy and every marked menu.

To see this, unfold each demanded token at an arrow, retaining just the finite tree of variable lookups and universals. For each universal list the finitely many term tokens inspected at its variable anywhere in the body. Enumerate their possible truth assignments. Require the corresponding body formula under each assignment whenever the atom for its true and false lists holds, using the actual type demand of this universal. This is equivalent to the original universal because the list records every possible lookup. The procedure also works when the variable is absent or the bag empty. Starting at a closed type leaves no free lookups.

Use p as the result of V. Give the outer Y binder empty demand. When Y denies p, a token at B(Y) with type demand k, first demand A, second demand consisting of the functions with singleton demand [x] and result p for x in D, and result p, answers exactly ¬E(k,A,D). A function with this B demand alone and result p at B(Y)→Y answers E. Put F in disjunctive normal form. Each clause gives one U demand, using its negative literals in the first slot and its positive literals in the second, no Y demands and result p. At Y denying p, this demand answers the negation of the clause. The U demands form a bag C. Add one further U demand with no literals, Y demands [p]+C, and result p. This extra demand always passes since it requires Y(p) to conclude Y(p). Take this enlarged bag as the arrow demand of V. The empty disjunction is allowed.

If Y accepts p the test of the arrow always passes. Otherwise it answers F. In C117 a rejecting Y is always possible, and in C118 one is possible whenever the name of p is active. Inactive p passes already at S. Hence the constructed token at V preserves the answers in both models. Its result spine recovers p, giving injectivity. The weight of the extra demand is the negative of the weight of C. This proves preservation of all compatible grades, even when the same token occurs many times. No term is claimed.

### What the extra demand costs

[Pad](../formal/FrontierResearch/ChargedTests/Pad.lean), [Literals](../formal/FrontierResearch/ChargedTests/Literals.lean) and [Acyclic](../formal/FrontierResearch/ChargedTests/Acyclic.lean) exclude **every** such padded bag as a rigid token if no token returns to itself in exactly three term-result steps. A concrete web stores a name, an integer and an index. A result increments the integer, and the index codes the bag and the next index.

At the zero private tariff, price Y at zero on p and one elsewhere. Use zero for all remaining choices. Every literal and every clause has bill zero, since all its Y results are p. Each whole clause code c differs from p, as three term-result steps from c give p. The extra demand therefore has bill minus the number of clauses. The outer bill is the number of clauses. Rigidity would require zero. With no clauses, choose the empty relation for Y. The extra demand passes at zero, by the unsuppliable Y premise, and the outer result fails. This too contradicts rigidity.

[Boolean](../formal/FrontierResearch/ChargedTests/Boolean.lean) checks an explicit one-clause comparison. At H(V) demand a nonempty type bag k and no handler, with result z. The answer is that every permitted pair covering k must accept z. Its padded counterpart at V uses the negative literal ¬E(k,[],[z]). The two tokens agree for every C117 policy, C118 marked menu and compatible grading. They disagree on rigidity without assuming any split.

### Why deleting the padding matters

In this one example, dropping the extra demand restores every charged answer. Here is an ordinary check. Write Y for the cost set at p chosen by the outer binder. For each pair admitted at the first quantifier and each supply price u of k write P for the assigned price set at z. The original token requires r+u in P for every such choice. The literal has price set Bᵧ consisting of the r with r+u in (P ⊸ Y) ⊸ Y for every choice. Without the padding the proposed answer asks for r in (Bᵧ ⊸ Y) ⊸ Y for every Y. The original answer suffices by direct evaluation. Conversely fix a choice and u, and take Y = P. Since zero belongs to P ⊸ P, every b in Bᵧ satisfies b+u in P. Thus u belongs to Bᵧ ⊸ Y, forcing r+u in P. The single clause already has weight zero because the literal has the original token's weight. This calculation explains why the counterexample to padding does not exclude programs at V.

## A test of the whole chain without programs

Even the charged chain can be simulated as individual observations. This ordinary argument uses the fixed type J = ∀Y.(H(Y)→Y)→Y. Write yᵢ = a₂ᵢ, with the distinct names of C118, and z for the guarded token skipping the handler and returning a₀. It is the prescribed initial token at J and has the same cost set C₀ at H(Y) regardless of Y. Let Fᵢ(C) be the price set of the i-th pair token at H(Y) when Y gives its child yᵢ the cost set C. Put Cᵢ₊₁ = Fᵢ(Cᵢ).

For any cost d, if d+C is contained in D then d+Fᵢ(C) is contained in Fᵢ(D). In the first map the child is the result. At each of the next two domain steps passage through ⊸ reverses the inclusion with the same shift. In detail d+C ⊆ D implies d+(D ⊸ E) ⊆ C ⊸ E. Skipped demands and the guarded intersections preserve the inclusion with shift. This proof allows empty sets and arbitrary menus.

For n positive, take the J token with empty outer type demand, result yₙ and one demand at H(Y)→Y per stage 0 through n. Demand zero takes z and returns y₀. Demand i+1 takes the pair token with child yᵢ and returns yᵢ₊₁. For any Y, supplying these demands at prices u₀,…,uₙ gives

    u₀ + C₀ ⊆ Y(y₀)
    uᵢ₊₁ + Fᵢ(Y(yᵢ)) ⊆ Y(yᵢ₊₁).

Induction gives u₀+⋯+uₙ+Cₙ ⊆ Y(yₙ), sufficient for every price in Cₙ. For necessity assign Y(yᵢ) = Cᵢ and offer each demand at zero. The distinct names permit one assignment. Thus the price set is exactly Cₙ. For n zero retain z. In C118 the analogous assignment is allowed since an inactive result name gives truth. For grades the summands cancel to the grade of z plus the even result weights minus the odd ones. There is even a permutation exchanging the pair of the previous J token and its new representative at each stage. Different stages have different names and within one stage the two type demands are singleton and empty respectively.

This permutation handles only the displayed inputs. It neither transports arbitrary J subtests inside H(J) nor supplies table entries for a program. Which additional constraint on the action of one actual encoder at **all** inputs prevents a different simulation at every stage? TLCA 17 remains open.
