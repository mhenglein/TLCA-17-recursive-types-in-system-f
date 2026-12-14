# When can one observation notice every single deletion?

14 December 2026 · 17-ARBITRARY · A131 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7709568084) · base 9ba66c5df5a8deab8739de22bae0ea5c1f4108eb

## Route before implementation

The [C125](nested-choices.md) choice is between sets of strings. At a fixed pair a failure of disjointness is witnessed by just two strings. The mixed fold inputs can reproduce it. The empty-path factor in [C126](empty-path.md) uses independence of the answer variable. Try a different demand with no such hypothesis.

Change only the payload in H of [C100](carrier-amplification.md). Write W(B)=∀Z.(B→Z)→Z and put

    G(X) = ∀A.(∀B.(B→X)→(B→A)→W(B)→A)→A.

This is a separate fixed positive body. Check the bridge from the exact full law to the open split as in C100. For a split seek a **single** observation that fails at T and passes on deletion of any one of an infinite family of permitted predicates at one label.

Use the [C124](choice-unions.md) star with the same leaves y,d. At label 0 use base, true only at tips. At 1 offer a signal for every natural i, false at the root and true everywhere at tips except that d is accepted only at (i,false). At 2 offer those same signals, with the two additions of top and a permanent substitute for each signal, equal on tips and accepting y at the root. Delete the signal at i from 2 alone. Keep the ordinary unrestricted empty label choice. Thus tip answers agree at every type, including under a fixed assignment. Simultaneous payload bags at a deleted predicate are covered by top.

In G(T) ask at 0 for one handler test at 1. Skip its first two maps. Demand a W(B) test at 2 which asks for one map from B to Z reading d and returning d, with outer result y. If B and Z are signals, this map holds at the root precisely when they pick the same tip. So W(B) should hold exactly when that B signal is missing at 2. Top and substitutes should never interfere. The existential handler should test whether any signal is missing. Test all signs and the implication at tips.

### Upper test at arbitrary types

Prove a bound at each fixed token and environment. In positive positions transfer passage on deletion back to passage before deletion, with finitely many exceptions. In negative positions transfer in the reverse direction. Seek uniformity over any prefix of arbitrary extra variable assignments. In the negative universal case the prefix grows, as the choice for the variable may depend on the deletion. In a positive universal without that prefix, use one witness to failure, if any. Only its one choice has to be protected. In a positive quantified reader use top for coverage, even in an arbitrary prefix. Include a rule to restart on a subexpression independent of the varying variables. At arrows collect finitely many exceptions from the entire demand bag and the result, using agreement at every tip.

The first proposed proof used a permutation of interchangeable tips fixing an arbitrary environment at the finitely many relevant tokens. For mixed inputs the deletion argument may avoid the need to construct this permutation. Try to isolate the exact **positive guard under a negative binder** that actually changes on infinitely many deletions. Check both Joint and Binary and the role of their innermost readers. Compare C108's alternation result, which varies the body. A necessary shape constraint still leaves arbitrary finite representations open. A route onward is to ask how often a single trace can reuse the very same correlated test when choices can vary independently.

## Revision to the menu

Add one more permanent option at 2, the predicate called bottom in the proof. It is false at the root. At every tip it holds on all tokens except d. In particular it holds on y there. It is the least *offered* predicate at 2. It cannot cover the chosen signal on d, hence the W test still passes for this option. The two comparisons with this predicate and with the matching substitute will locate the particular observations of the variable.

## Result

For this single G every representation must have a positive binder under a negative one at which the actual output of a specified trace can distinguish individual signals for unboundedly many indices. The binder must read its own variable at two different tokens, one positively and one negatively. It must also read some earlier variable introduced since the first negative binder on that path. [C127](../research/claims/C127.md) excludes the two mixed reader carriers for G, independent of the programs, and classes closed under repeated folds. TLCA 17 is open.

### A single test for any missing index

G has one positive occurrence of X. In a step for G postcompose the first map B→X by j:X→T and keep the second map and W(B) payload. This gives G(X)→G(T) without using the recursor argument of the step. With j the identity this map η-contracts to identity. [Specialize the full open law](../formal/FrontierResearch/FiniteExceptions/Body.lean) at G(T) and this step. The resulting decoder splits the constructor on a variable.

Use the [menu](../formal/FrontierResearch/FiniteExceptions/Menu.lean) for each S ⊆ ℕ. The signals present at 2 are exactly those with index in S. Labels other than 0,1,2 have no options. Each permitted nonempty label predicate is a singleton. For the empty one all persistent assignments remain available. Every subset has precisely the same readings on tips as the full menu, even with any fixed variable assignment. A missing signal and its permanent substitute have equal restrictions there.

At G(T) use the three singleton type demands in the plan. For B at 1 selecting i and Z at 2 selecting j the d map passes exactly for i=j. It compares on the whole star. Since Z at y is false at the root and true at all tips, the W test for that Z passes exactly for i≠j. For top and the substitutes the conclusion Z(y) is already true throughout. For bottom the d map fails at the root. This proves that the W test at i passes iff i∉S. The handler with two skipped maps and answer base passes iff every i belongs to S. The outer application negates this at the root. [One and the same probe](../formal/FrontierResearch/FiniteExceptions/Missing.lean) therefore passes exactly for proper subsets. The C117 trace and C124 typing theorem transport this equivalence to the actual output at T for all S. In contrast, the following upper test will use just **single deletions**.

### Which failures need only finitely many choices?

Fix a type t, a token z and a fixed environment σ. A prefix of length n consists of n further variable assignments prepended to σ. Require the resulting environment to be persistent. At positive sign ask for a bound b such that whenever i≥b, passage at z after deleting i implies passage before deletion. At negative sign ask for the reverse implication. The bound must work for all such prefixes. Write safe(n,sign,t) if this is possible at each σ,z. There is no bound uniform over z. At n=0 and positive sign a failure with the full menu can then be cured by only finitely many individual deletions.

[At an arrow](../formal/FrontierResearch/FiniteExceptions/Bounds.lean) take the maximum of the bound for the result and the bounds at the opposite sign for the finite bag of domain demands. At the root this proves the desired implication. At the tips the readings agree regardless of the index. At a negative universal, it suffices to transfer at the body with prefix length increased by one. All offered choices after the deletion were offered before it. At a positive universal with n=0 either the full test passes or we can protect a single witness to failure. Such a witness at most needs protection of one index. It suffices to transfer at the body with this choice fixed, again with n=0.

### A necessary event inside the encoded observation

Suppose transfer fails at a positive universal under a varying prefix and the body does transfer uniformly even with the new choice added to the prefix. For arbitrarily large i, there is a persistent assignment where the universal passes after deletion and fails before. Take i beyond the body bound. On the **full** menu, the body passes for every choice still permitted and covering the guard. Hence its failing choice must be precisely the deleted signal. The type demand here cannot be empty, since an empty demand would still allow the signal under the empty label predicate. All its entries are 2. Thus for arbitrarily large i there is an environment, fixed outside the prefix, making the body pass for every other option at 2 and fail for this particular signal. [This isolation](../formal/FrontierResearch/FiniteExceptions/Moving.lean) need not use the same environment for different i.

Compare to the matching substitute. Only the root at y changes. Compare to bottom. Only tip (i,false) at d changes. Tracking the direction of each implication forces [positive use at y and negative use at d](../formal/FrontierResearch/FiniteExceptions/Visits.lean). Here a use means reaching a type variable at that term token in the traversal of the body. An arrow result follows the result token. An arrow input reverses sign and requires membership in the actual domain bag. A universal follows the result of its type slot. If no occurrence of a prefix variable were visited, changing the prefix could not change the answer on a fixed signal. Take a second isolated index larger than the first, and compare on the first signal. [Some prefix variable is therefore visited](../formal/FrontierResearch/FiniteExceptions/Prefix.lean).

If the body bound fails, continue inside the body. This [descent](../formal/FrontierResearch/FiniteExceptions/Locate.lean) is on the finite type. Start with n=0 and positive sign. A positive universal at n=0 keeps n=0. Each negative universal increments n, and each positive one with n already positive also increments n. The event above thus occurs below a negative binder, and n counts the variables from the first such binder onward before the site. The visited earlier variable might belong to an intervening positive binder. This is a necessary property of a token reached by the programs. The auxiliary environments are semantic witnesses. There is no assertion that all these choices occur in a single reduction of a term.

### Consequences and boundary

[The closure rules](../formal/FrontierResearch/FiniteExceptions/Closure.lean) give safety at positive universals with either uniform sign for their own variable whenever the body is safe in the extended prefix. Otherwise the necessary event would contradict that sign. They allow ignoring an unused prefix element by weakening and fixing a varying element when returning to n=0. This gives safety on every derivation of the C125 Block grammar. In particular a positive P(B) uses its quantified variable only negatively.

For C(D)=∀Y.(D(Y)→Y)→Y the outer choice at n=0 can simply be held fixed in a failure. Safety at D with Y fixed thus gives safety at C(D). This does not require D to be monotone in Y. Both [actual mixed reader inputs](../formal/FrontierResearch/NestedChoices/Controls.lean) have a Block derivation at n=0. Therefore no pair splits G into either reader carrier, even though their own recovery and iteration laws still hold. The [controls](../formal/FrontierResearch/FiniteExceptions/Controls.lean) also give every Wⁿ(C(Hᵐ(Y))) for m,n≥0, with Y the variable bound by C. Repeated applications of the two closure rules allow arbitrary finite compositions of C and W on safe inputs.

[C108](../research/claims/C108.md) counted alternating signs for a family of bodies. The present test at G requires more than a sign pattern. It forces actual uses at specified tokens, a nonempty specified label and a family of alternatives compared under the full policy. [C125](../research/claims/C125.md) could not remove monotonicity in its fold argument by the same choice test. G has a different payload. No previous exclusion has been enlarged to G by an assumed implication between the bodies.

Finally G(U) itself admits this probe and path for any U. This explicitly checks the limit of the condition. The next question is whether one can force a common dependency between the choice at 1 and the inner test at 2, even if an unrestricted assignment mediates between separate subexpressions. A local test at one inner binder cannot by itself give descent through arbitrary representations.
