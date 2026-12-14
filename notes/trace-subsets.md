# Can a binder see the exact set of its own selected traces?

14 December 2026 · 17-ARBITRARY · A133 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7710646776) · base fdb59dedd423832aa9f5b537906daae3c7807c34

## Route before implementation

The C128 whole-value test admits nonrecursive examples. One trial token can survive an arbitrary number of projections because its slots are empty. Guard the ith trial by its own type label i+2. No interpretation of a closed type accepts a value containing that token if all these labels admit the least candidate. Test at least two distinct labels which cannot both pass through a single answer instantiation.

Let e,d split H(T) into T. Fix **any** selector f of C117 traces. For every set of input tokens B, the actual value e(B) contains the selected images f[B] together with the constant outputs Z=e(∅). The decoder on this smaller set still returns exactly B. Downward closure should give the whole-value equivalence H(T)(B) iff T(Z∪f[B]) for every policy. No closure assumption under adding Z is warranted.

Build tokens pₙ and qₙ=f(pₙ) by recursion. At stage n define a handler request Gₙ guarded at M={1} and returning the leaf aₙ. Demand from the first map an identity point on trial n. When n>0 demand from the second map aₙ₋₁ on the bag of **all** qⱼ with j<n. Demand from the payload at every label k+2 with k≤n each qⱼ for j<n and j≠k, ignoring its term argument. Now pₙ returns aₙ on the handler bag G₀,…,Gₙ, with empty answer label demand. The indices in all its q dependencies are smaller. Write Q for the set of all qₙ.

Allow all candidates at the empty label and at singleton labels i+2. At M allow all initially. In the restricted policy keep precisely those candidates containing Q, admitting a trial or missing some Q with one qᵢ deleted. Test with the handler consisting of every Gₙ. Against a candidate containing Q the second map must return every aₙ on Q if every answer is obtained. The first map prevents this for a trial, and the payload for a missing deletion. The handler should therefore be legal for the answer missing at least one leaf, even though all pₙ together return every leaf.

For the converse, first justify finite prefixes without assuming that Q passes. Use candidates of subsets of previously justified outputs and induct on the required prefix of leaf answers. For a proper subset of the pₙ use as candidate all subsets of single deletions of Q, plus the subsets of one trial with absent index. The first map can ignore that trial, and each individual argument for the second map supports only a finite prefix, already justified. The payload supplies all single deletions at their respective labels. At baseline no trial is needed. Check the circularity risk that some q might itself be a trial, by proving finite baseline passage before using the whole set.

Localize the first lost choice as in C128. The rejected candidate at that very site must include every proper subset of Q. Enlarging by Q now forces an **exact** observation of Q, while restricting to miss one deletion forces a negative observation containing that deletion. Test whether this forces a strict descent of trace addresses. Check what constant outputs can contribute, the projection example, both recovery splits and all dependencies of the full law.

### Strengthening after the first successful test

The initial route gave a positive observation of exactly Q, but a negative observation could include arbitrary other tokens. Try to suppress **just one candidate** at M, the collection of proper subsets of Q. For this the first map must test every token outside Q. Repeat each token z at unbounded stages. At stage i test z as well as the guarded trial if z is not itself any trial, has not occurred earlier among q, and every f-preimage of z has first coordinate below i. This last check is independent of the current q. It protects qᵢ and all future q since pⱼ has first coordinate j. Injectivity of f eventually allows any outsider to be tested. Keep the guarded trial for the missing-index argument. If this succeeds, the negative observations will be exactly each single deletion, all outside singletons will be visible positively, and the location can be sought under deletion of just this one hidden test.

## Result

Let H(U)=∀A.(∀X.(X→U)→(X→A)→P(X)→A)→A with P(X)=∀B.B→X. For any split H(T) ≤ T by closed e,d, take **any** global C117 trace selector f for e,d. The sequence of actual traces below depends on f. Each selected qᵢ has first coordinate i. Its type slots on the entire result path are empty. Write Q={qᵢ} and Z for the encoder's constant output tokens.

There are two policies with one difference. At M the smaller policy omits precisely the test accepting exactly the proper subsets of Q. Under the larger policy Z∪Q passes T. Under the smaller, for **every** set of indices S,

    Z ∪ {qᵢ | i∈S} passes T    iff    some index is absent from S.

This includes infinite proper subsets. There is no assertion of failure on Q without Z. At one negative universal of T within Z∪Q the same body value and surrounding assignment must admit all of the following observations of its bound variable.

* The exact set Q positively.
* Every singleton outside Q positively.
* Each set Q with one qᵢ removed negatively.

Signs here start in the body. These observations occur within one argument of a single failing result test, with a different path allowed for each observation. Each qᵢ is needed for a separate return of this test.

### Keeping just the selected traces

In the [set interpretation of C128](successor-step.md) every test contains the empty set and is closed under taking subsets. Write [thin(B)](../formal/FrontierResearch/TraceSubsets/Thin.lean) for Z∪f[B]. This works for **any** open split S ≤ T. Cost erasure identifies the raw table of C117 with the function tokens of the closed program. Each f(p) needs exactly the bag [p] and every element of Z needs the empty bag. Thus thin(B) is a subset of e(B). Conversely d can extract p using f(p) and a finite bag from Z. By monotonicity and the open inverse, d(thin(B))=B. Typing and downward closure give

    thin(B) passes T    iff    B passes S

simultaneously for every set B and policy. This also works for [both genuine reader packages](../formal/FrontierResearch/TraceSubsets/Results.lean), with iteration retained at their own types. The argument does not use closure under adjoining constant outputs to a passing set.

### The challenge sequence

Use [all candidates](../formal/FrontierResearch/TraceSubsets/Menu.lean) at the empty label set and at singleton label sets {i+2}. Use M={1} for the distinguished menu. There are no other choices. Let aᵢ be the leaf with head i and τᵢ the same token with a type demand for i+2. Every carrier interpretation excludes τᵢ. Apply empty arguments through arrows and at the first universal choose {i+2} with the least candidate. This reduces to C128's leaf exclusion. A projection applying all singleton trials to the same legal label set gives a nonempty result at most once.

At stage i, choose an additional token wᵢ by the [preimage check](../formal/FrontierResearch/TraceSubsets/Watch.lean) in the plan. Use τᵢ as fallback. Repeat every token at unbounded stages via a pairing function. Any nonguarded outsider z is eventually chosen. If z has a preimage, its unique preimage has fixed finite head. After that stage the preimage check passes. Conversely if the check passes, no current or later qⱼ can be this z, since their source heads are j. This is a mathematical construction using the entire selector and the earlier q values, with no computability assumption on f.

Use [the following finite demands](../formal/FrontierResearch/TraceSubsets/Sequence.lean) for a handler token Gᵢ at label 1 and return aᵢ.

1. From the first map ask for τᵢ at singleton τᵢ and for τᵢ at singleton wᵢ.
2. At i>0 ask the second map for aᵢ₋₁ on the bag of q₀ through qᵢ₋₁. Make no such request at zero.
3. At each label k+2 with k≤i, ask the payload for qⱼ for every j<i other than k, ignoring the payload's term argument.

The input token pᵢ demands no answer label, asks the handler for G₀ through Gᵢ, and returns aᵢ. Define qᵢ=f(pᵢ). This strong recursion uses only earlier qⱼ. First coordinates make the pᵢ distinct. The qᵢ are distinct by C117 and disjoint from Z. [Heads](../formal/FrontierResearch/TraceSubsets/Heads.lean) gives the stronger conclusions about qᵢ. In the paired reading with constantly false label relation and arbitrary terminal relation R, all gates compare due to the nonempty label demand. Hence pᵢ compares to itself exactly when R(i,i). C122 transfers this fact to qᵢ. A true comparison of the terminal heads always suffices for a comparison of tokens, forcing head i. The constantly false terminal reading then gives empty type slots along every result projection as in C126.

### Failure and all the proper fragments

The smaller policy permits X at M if X admits Q, admits some outside singleton, or misses some single deletion. A test failing all three conditions is precisely the proper subsets of Q by downward closure. At the answer consisting of sets missing some aᵢ, the [handler of all gates](../formal/FrontierResearch/TraceSubsets/Reject.lean) passes in this policy. If all answers were returned in one call, the label set would have to be M. The second map on Q would supply all leaves, the first map on any outsider would have to supply a forbidden guarded token at some stage, and the payload would have to supply each deletion at its own label. Each alternative for X is impossible. But all pᵢ together on this handler return every leaf. So the input fails at H(T).

To check passage, fix any well-typed handler g at an arbitrary answer test Y. Call i enabled when g contains G₀ through Gᵢ. First show that Y accepts the set of aᵢ for enabled i<n, whenever the previous qⱼ for j+1<n are known to avoid all trials. The [induction](../formal/FrontierResearch/TraceSubsets/Prefixes.lean) starts at the empty set. For n+1 use a hidden candidate containing subsets of deletions of the first n selected tokens together with subsets of trial n+1. The latter ensures permission. Supply the [first map](../formal/FrontierResearch/TraceSubsets/Maps.lean) just at the points requested through stage n. It returns nothing on this candidate by clearance, the preimage check and distinctness of trials. The payload returns the corresponding deletion of the first n tokens at each k+2. The second map supplies only enabled replies at indices below n, admitted by the induction hypothesis. This one call gives all the required replies. Applying the finite-prefix conclusion under the large policy to the pᵢ through stage n and using thin transfer proves clearance of qₙ by induction. This avoids using the infinite conclusion in its own proof.

For the full input at the large policy, allow as X the subsets of any single deletion of Q. For a proper subfamily at the small policy, add subsets of the trials at absent indices and omit the corresponding first-map requests. Every individual x in X still misses some qₖ. The second map supplies aᵢ for enabled i when the prefix q₀ through qᵢ is present. Its replies on x are bounded by the finite-prefix conclusion at k. No uniform bound or closure of Y under limits is needed. The payload now supplies every full deletion. The call at this X supplies all needed answers. [Deletion](../formal/FrontierResearch/TraceSubsets/Deletion.lean) transfers both directions to T.

### One choice on one failing test

As in C128, [follow](../formal/FrontierResearch/TraceSubsets/Locate.lean) a failed implication using actual applications, type projections and argument sets trimmed to demanded tokens. At a negative universal stop if the smaller menu's body rejects the removed candidate C but passes on all options still available at M. Otherwise the failure persists below the binder. At the stopping site C consists of all proper subsets of Q. [Enlarging](../formal/FrontierResearch/TraceSubsets/Exact.lean) C to include Q changes only the answer on Q itself. Adding all subsets of an outside singleton changes only the answer on that singleton. These changes must be observed at positive occurrences. Removing from C the sets containing Q minus qᵢ removes just that one deletion. This forces a negative observation. The paths below the site may differ, but all these changes are tested in the smaller policy with the same surrounding assignment.

A [result test](../formal/FrontierResearch/TraceSubsets/Drive.lean) follows the type's result path choosing legal arguments at arrows and legal label sets and candidates at universals. Each token either fails to meet the collected input conditions or contributes its uniquely projected token at the end. Any failed membership yields such a failing test. Every qᵢ contributes a return of head i not supplied by constants or other qⱼ. Otherwise deleting qᵢ would preserve the same failure. For the [common test](../formal/FrontierResearch/TraceSubsets/Dispute.lean) trim arguments as above until one passes only in the smaller policy. Trimming preserves the entire result. Such an argument must occur because all universal choices along the spine remain legal in the large policy, where the value passes. The negative binder is reached within that argument. This does not force every individual token used on the way to that binder to come from Q. In particular constant outputs may also contribute to its demands.

### Boundary of the argument

A smaller semantic construction illustrates the risk of forgetting the programs. This is an ordinary argument. Take

    S = ∀A.(∀X.(X→A)→(∀B.X)→A)→A.

Build qᵢ directly by the same finite recursion, omitting f and Z. Use the same head i. An extra token z can now be tested once its head is below i and it differs from the earlier selected tokens and every trial. Combine the two maps into one X→A. Keep the prefix reply unchanged, and on each outsider request a fixed token b which is not a leaf. In the second argument request the same deletions directly, omitting the ignored term slot. No qᵢ is a trial since its outer type demand is empty. Use as answer the subsets of the leaves missing some leaf. Now outsider requests violate the answer test by b. The two other cases of the handler argument are unchanged. The finite-prefix and proper-fragment proof works because the outsider requests are disabled on each chosen X. Thus even a single map can implement these particular verdicts on raw tokens. This says nothing about whether the same two typed programs can transport the observations for all inputs.

The [full H law](../formal/FrontierResearch/TraceSubsets/Results.lean) gives the split by C100 with its prescribed constructor and decoder. No conclusion about arbitrary representations follows yet. Can the observation of Q at a bound variable be tied to a proper subexpression that itself has to preserve the *whole* type test of every child, including children that would disappear on projection to the current answer?
