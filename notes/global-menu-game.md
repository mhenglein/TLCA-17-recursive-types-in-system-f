# Which public arguments can inspect a fresh menu?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7722243236) · local 4348e62ff8c0ff04fb2f5c004cc5a667798162c5, main 8f27fe0.

## Route

Even an unused second positive binder can stop the [component criterion](global-interfaces.md#a-type-criterion-for-mixed-public-arguments). A choice there may guess an entire predicate. Change the question from the cost of guessing predicates to the dependence on a **set of predicates**. Give an arbitrary menu to a fresh label absent from the actual choices. The finite game's term tests can still see that menu at internal quantifiers. Ask which internal quantifiers can read the menu at an arbitrary address provided in a fresh input variable. A mere difference on one input can be paid for by an earlier choice. Require enough addresses to distinguish more menus than can be represented by all the earlier choices together.

Test both signs, simultaneous binders sharing a field, a detached copy of the whole stored type, the relay and both reader examples. The ultimate target is still a contradiction for every closed T at one fixed body. Check for a strict loss under the same capacity measured again at a deeper group. Stop or pivot on the exploration limit if that fails.

## One necessary edge

Use Z(S)=∀A.(S→A)→A, a split Z(S) ≤ T on an open input, and the notation of the [public argument game](global-interfaces.md#what-gets-tested). S and T are arbitrary finite closed types. Allow b:O. For the recursion test take S=T. As before the result also applies to H.

Use the [group graph](global-dependence.md#a-finite-graph-of-choices). In a leading term domain U of S, take a group of sign s reachable from a leading type variable X. Use signs at U itself. In T delete the groups on the leading result spine.

**Necessary condition.** There must be an edge between remaining groups of T ending at sign **opposite** to s. There is no limit on the number of binders in any group. A positive binder in a leading domain of S reached from X requires an edge ending negative in T, and a negative binder requires one ending positive. The argument below locates such an edge at an actual term test.

### The lower experiment

Let G be the closed graphs and κ=|G|, λ=2^κ. Choose R⊆G. Use a single graph x as the input at U and bottom at the other term slots. Give X a predicate X_R. At one wide tag vary a nonempty menu indexed by W⊆P(G). We can arrange

    x passes at U    iff    R ∈ W        for s negative,
    x passes at U    iff    R ∉ W        for s positive.

The graph, all tags, and the other free assignments are fixed independently of R,W. The map R ↦ X_R is independent of W and the menu is independent of R. Increasing W increases the permitted set at the one tag by inclusion.

Use the [row comparison](global-dependence.md#building-tests-at-a-prescribed-type) and the [attachment prefix](global-relative.md#a-lower-bound-against-an-oracle-chosen-later). Only the oracle row is needed. Write the entire signed row R in X_R. Along a path from X to the chosen group, give each group all possible rows and insist on agreement along its internal links and its incoming edge. At the last group one binder uses a fresh private label. At that label allow the rows from W and also a dummy choice with a different flag. Require the true flag in the main test there. This is the prompt test of the path construction with a fixed prompt, including if the chosen variable occurs only as the result. Keep the same comparison and constant tables at the dummy. A binder at which one imposes an incoming equality can also be chosen for the flag.

Thus at the last group a matching tuple for the main rejection exists exactly when R belongs to W. All earlier choices on the path are available and agreement forces the row. Skipped levels pass the negation in the same way. Negation at each spine from the last through the root gives the indicated signs. No quantification over W inside a graph, formula coding or uniform first-order description of the menus is needed.

### What the game can read

Use the game in [calculation 3](global-interfaces.md#what-gets-tested). The proof of the winning equivalence only needs admission of actual type applications, which holds at these arbitrary menus by the same width argument. In particular all its dynamic choices range over fixed sets. The earlier predicates used on the public tree can depend on W, but are fixed before the fresh variables of Σ. There are at most λ possibilities for the tuple of those predicates.

Consider each public term gate with its actual sign in the winning formula. Regard all predicates of public binders opened in calculation 3 as free sources for the test of the gate. Factor the internal predicate quantifiers in this test by groups. Put the truth sets on graph tuples of all maximal detached parts into the earlier data, as in [the relative upper bound](global-relative.md#a-relative-rank). This needs no definability of those sets. In particular a guard saying that a predicate is permitted can just be used inside its own group. The guard can depend on W. The factorization uses nonempty menus, including at vacuous binders.

One can first remove whole unrelated components. Use either rule for [the fresh predicates and copies](global-interfaces.md#which-choices-have-to-carry-the-fresh-predicate). Join dynamic choices when they occur together in a term gate, taking account of forced parameter entries and of the identifications in the copying rule. Include X as a vertex for its occurrences at forced entries. Fixed earlier predicates and other fixed parameters need no vertices. Only the component of X is required. Indeed eliminate dynamic quantifiers from the inside out by positive Boolean combinations of separate factors, as in [the previous proof](global-interfaces.md#proof). Treat all factors separate from X at the end as additional earlier data. They are independent of R, even if their predicates included all possible guesses of R. This argument permits arbitrary alternation between components.

In any remaining gate, an internal group reachable from the sources has an incoming edge in T after deletion of the leading spine. For the first step of such a path the variable from the actual public opening occurs in a child assigned to that internal group. The opening is off the leading spine. Subsequent steps are internal edges. The last edge requires no assertion about the signs of the intervening groups.

Suppose no such reachable group has sign opposite to s in T. In the winning formula all these groups then have sign opposite to s, because the public signs reverse. For s negative they are universal. Increasing W can only make the remaining tests harder to pass, provided earlier data are unchanged. For s positive they are existential and increasing W can only make passage easier. This uses ordinary monotonicity in a quantified range at **fixed predicates** for the surrounding binders. The candidates for old and new rows are fixed tables. All graph quantifiers, all dynamic choices, and the positive Boolean combinations preserve the stated comparison. No bound on the number of dynamic quantifier blocks is needed.

### Why the earlier data cannot pay

The tuple consisting of the earlier predicates and all detached truth sets has at most λ possible values. There are finitely many tests on finite graph tuples. This cardinal bound also covers the extra data from removing unrelated components.

There is a chain of more than λ distinct menus. Let μ be the least infinite cardinal with 2^μ>λ. There is one by Cantor and μ≤λ. The tree of binary sequences of ordinal length less than μ has at most μλ=λ nodes. Label its nodes injectively by rows in P(G). For each full branch of length μ take the set of rows at nodes lying to its left, putting each node between its zero and one subtrees. These sets are linearly ordered by inclusion. At the first difference of two branches the common prefix itself separates the cuts. The argument works also for singular μ.

Choose two strictly nested sets W₀⊂W₁ along this chain with identical earlier data. Now take R in their difference and use the **same** X_R in both games. The lower comparison is false then true for s negative, true then false for s positive. Both contradict the upper comparison. This proves the condition. Independent review checked the chain, the order of choices, both signs and removal of components.

## Examples and limitations

Take either shape, where V(A) can vary.

    T₊ = ∀A.(V(A)→A)→A      T₋ = ∀A.V(A)→A.

* At V(A)=∀B.∀C.(B→A)→(B→C)→A there is a two-binder group. It meets A in the first child. For S=T₊ a positive endpoint is required in the remaining graph, and for S=T₋ a negative one. There are no edges at all after deleting A. The argument works also with arbitrarily many additional binders linked at that spine. The earlier single-positive-binder hypothesis fails at T₊.
* At V(A)=∀B.(B→A)→(Z(B)→B)→A there is now a later group of the same sign as B linked to B through the domain in Z(B). Both T₊ and T₋ meet their respective necessary conditions. The issue is the location of the extra dependence.
* Each of [Joint and Binary](global-interfaces.md#the-two-reader-carriers) requires both signs but has only an edge ending negative after deletion. Thus this test also excludes both carriers for Z and H while allowing the actual reader equations. At the **identity target** Z(S), a source group reached from X in U lies under X in a positive copy of S. Its last incoming edge is still present after deleting the leading answer of Z(S). A criterion forgetting this detached copy could falsely exclude the identity.

A stronger version asking that every binder on a single spine cost another successive public edge does not follow. One child can compare an entire row from each of several independent binders. Even the shape with a later group need not pay separately for all the earlier choices. A menu at one group can already encode a relation on **any finite tuple** of rows by putting a tuple into one row. For an additional obstruction one must address how a typed term makes the comparison available.

## Checks

The [probe](../experiments/global-projection/menu_game.py) runs with `python3 -B experiments/global-projection/menu_game.py` at local 4348e62 plus these additions. Python 3.13.13, SHA-256 `d196e0e831386f60e983fc35c64181cce844069ade2e58abe950e034fe915c10`. The three-transfer program, both actual reader controls and the two late callbacks using the reader carriers gave nine typed checks with 273 cached contractions. The finite cut construction gave strictly ordered sets of the expected sizes through depth seven. Both signs of the main row test passed 1,984 comparisons. These use four possible rows, every subset, and at most five spines including skipped levels.

For 2,411 types through eight nodes with one allowed free variable, put each into the two displayed shapes. A direct check for a child containing an earlier and a local variable agreed with the endpoint signs from the grouped graph in all 4,822 cases. Testing S=T gave 416 failures of the necessary condition. The identity control Z(S) passed in every case. The counts are over expressions, with no claim about actual retractions in the surviving cases.

The menu argument is an ordinary proof. The problem is **open**. It bounds the signs of dependencies available after the fresh slots appear. A deeper linked group of the required sign can still inspect the menu. The next question is whether the **same actual programs** can both supply all those arguments and use them to recover an arbitrary input.
