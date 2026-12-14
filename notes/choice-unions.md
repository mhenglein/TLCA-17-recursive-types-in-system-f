# Can unrelated fold inputs test dependent choices?

14 December 2026 · 17-ARBITRARY · A128 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7707319412) · base 1e47a0f77da25b43c018c8ac9bf8cfc84916a938

## Route before implementation

Try to remove the bag bound of [C123](binder-prices.md) completely. The issue is a dependent choice made at a second binder while the first choice is still in scope. Can a single assignment to a fold result store enough information for arbitrarily many separate calls to test this dependence?

### A family of tests on one web

Use the C117 multiset interpretation of programs. Change the type tests. Use a root with countably many incomparable leaves indexed by pairs (n,b) of a natural and a bit. Use persistent predicates on term tokens, with truth at the root implying truth at each leaf. Arrows and universals check all future worlds including the present. A type operand which is a variable retains its tag set and persistent predicate. The empty set of labels admits every persistent predicate. Prove the interpretation is persistent and admits compound instantiation with this empty set. Use the actual programs and the same trace in all these tests.

Work on the C120 forest. For two sets M,N of bit strings of infinite length, use distinct labels i,l,u,k. A nonempty demand can only be covered by a single label repeated. At i offer one predicate for each s in M, at l one for each t in N. At both also offer the constantly true predicate. This makes the simultaneously coverable bags at each of these labels independent of the sets. Fix distinct tokens d,y with y a leaf token. At either label each string predicate accepts y just at the leaves. At leaf (n,b) it accepts d for b = s(n) at i and for b different from t(n) at l. At u offer a choice for each single leaf, accepting d there and nowhere else. At k allow a fixed predicate accepting y just at the leaves.

### The lower bound

In J = ∀Y.(H(Y)→Y)→Y take a Y demand at i and one fold request, itself taking one H(Y) input with an A demand at l and a single handler at X label u. Require both maps from X, each at d with result d. Skip the payload P(X). Use y for all remaining results. Seek acceptance exactly for disjoint M,N. For two strings the successful handler refutation should require a choice of one leaf passing both maps, hence a position of difference. Ensure every implication at a later world is accounted for.

Above this child p add the C120 layer N(p) at k,u with both results y. Seek exactly the same test at H(J). By C122 the chosen trace for this layer must have output q with outer type demand empty or containing only k. Thus its outer choice at J is unrestricted or fixed. Disjointness has to hold for that **one** q on all pairs of sets.

### The upper bound

For any fixed persistent Y and input at H(Y), simultaneous truth on two policies should imply truth on their union. A choice of A comes from one side. A negative X choice remains available. Testing P(X) is unchanged because any bag that can be supplied under a type demand on the union can be supplied on either side. Pointwise coverage alone fails for simultaneous arguments. Include the top predicate on both varying labels.

At J the fold requests are clauses. Whenever every H(Y) input passes, Y must include the result token. At empty type demand take the least closed assignment by intersection or iteration. At a leaf consider all subsets of the finite list of possible results. At the root use the least leaf sets and again try all subsets for the root. Record each clause's premise separately, including when two requests have the same result. A nonempty demand at k only requires records at the fixed predicate. Seek a record fitting into a subset of a countable set such that success on two policies with the same record transfers to their union.

Take all complementary partitions of the set of strings. Two different partitions have the same record by diagonalization. Their union has nonempty intersection, contradicting the lower bound. For arbitrary representations identify the property of the fold inputs used in the upper bound and try to extend it to other types. Check both recovery packages. The goal remains the full law at arbitrary representations.

### Simplification after falsification

At i,l also allow every persistent predicate already true at y at the root. This includes top. It adds no burden at the lower observation and supplies stand-ins at the leaves. Given any additional choice on the union, make y true at the root while keeping exactly the same leaf answers, since y is already true at every leaf of a string predicate. Thus H(Y) at either side implies H(Y) at the union at every leaf, with fixed Y.

Following independent review, avoid iteration. If the conclusion is tested at world j, retain just the finite set R of clause results already true there in a prospective model. Intersect the persistent assignments containing R at j and closed at every strict successor. This intersection contains R and remains closed there by positivity. Use a fixed base policy with the same leaf behavior for this operation. The intersection is below the prospective assignment. Record for each such R and world every individual premise at this intersection. If two records agree, every clause firing at the test world on one side fires at the union under the original assignment. The intersection is therefore also closed at j on that side. This retains the countable-record diagonal without a convergence argument.

## Result

**There is no open split H(J) ≤ J for any closed typed programs.** In particular J admits no solution of the full H law. There is no bound on the multiset sizes or number of calls. [C124](../research/claims/C124.md) also gives a condition on all carriers. The original problem remains open.

Here [H](../research/claims/C100.md) is the single positive body below. T is any closed System F type. J is the ordinary Church iterator type for H.

    P(X) = ∀Z.Z→X
    H(T) = ∀A.(∀X.(X→T)→(X→A)→P(X)→A)→A
    J    = ∀Y.(H(Y)→Y)→Y

A putative constructor C and recursor R must satisfy

    R[Y] g (C p) =βη g[T] id (R[Y] g) p

with Y,g,p independent. C100 gives a left inverse on an open variable. In fact the contradiction at J needs only this left inverse. C123 could exclude two requests under specific conditions, and C122 left open a comparison using structured returns. Here **the input changes**. A single new input rules out all outputs of a split at once.

### Why the choice of predicate matters

Use the same [web, terms and traces](../research/claims/C117.md) with a new [type interpretation](../formal/FrontierResearch/ChoiceUnions/World.lean). The ground frame is the star in the plan. A policy relates sets of type labels to persistent predicates on tokens. Every persistent predicate is allowed with the empty label set. An arrow accepts at i if at every j above i, acceptance at j of all requested arguments implies acceptance at j of the result. A universal checks its body at i for all allowed pairs whose label set covers its whole demand bag. Persistence gives the same checks at all later worlds.

In the [typing proof](../formal/FrontierResearch/ChoiceUnions/Typing.lean), compound instantiation has empty label set and uses precisely the actual interpretation of the compound type. A variable keeps its assigned pair. At an abstraction we can offer the full argument predicate at the chosen later world because all old context values persist. At a type abstraction offer the entire chosen label set. Thus any one actual trace of a split gives agreement in both directions **for all policies and worlds**. The extra decoder inputs in a trace come from the encoder on no inputs and already pass. No definability of a semantic predicate is needed.

### One observation with two related choices

Use the [C120 forest](../formal/FrontierResearch/TraceRelabeling/Forest.lean). Write y,d for leaves 0 and 1. Use labels 0,1,2,3 for k,i,l,u respectively. In [the policy](../formal/FrontierResearch/ChoiceUnions/Menu.lean) determined by two sets M,N of bit strings, each nonempty label set permitted is a singleton.

* At 0 the only predicate is false everywhere at the root and true everywhere at the tips.
* At 1 and 2 include every persistent predicate true of y at the root. Also include the string predicates for s in M and t in N respectively. They fail everywhere at the root and pass on all tokens other than d at each tip. At (n,b) on d they require b = s(n) on the left and b ≠ t(n) on the right.
* At 3 offer, for each tip, the predicate true at that tip on every token and false elsewhere.

At an arrow use one input when shown and skip all others. At each universal name the singleton label. The [child](../formal/FrontierResearch/ChoiceUnions/Lower.lean) at J asks for Y at 1 and returns y. Its single fold request returns y and takes one H(Y) input. That input asks for A at 2, returns y and requires one handler at X label 3. The handler returns y. On each of its two maps ask for input d and output d. Skip P(X).

Any extra predicate at 1 or 2 already accepts the result y so adds no constraint. For strings s,t, at X supported on tip (n,b), the two maps pass together exactly for b = s(n) ≠ t(n). A handler passes at the root iff no such tip exists, that is, iff s = t. Indeed all its later results y pass. At H(Y) the input therefore passes at the root iff s is absent from N. The fold request and the final arrow add two negations, since y passes at every tip and fails at the root for a string. Quantifying over s gives disjointness.

### One more layer at an arbitrary carrier

For **any** z tested at T, use the [source](../formal/FrontierResearch/ChoiceUnions/Church.lean) at H(T) with label 0, one handler at 3 and all results y except the first map's result z. The first map skips its argument. Skip the second map and the payload. At the root this gives exactly the test on z, by two negations and persistence. Label 3 has at least one option.

By the [paired comparison](../formal/FrontierResearch/PairedTraces/Spine.lean), the source fails its self-comparison allowing only label 0 and comparing no leaves. This failure is preserved by each actual trace. It propagates down every sequence of term or type result projections. Therefore at every such projection the output type demand is empty or consists entirely of 0. The [general theorem](../formal/FrontierResearch/ChoiceUnions/Results.lean) obtains these copies of **all** z with one injection selected before M and N. No condition on an argument subtree has been inserted here.

### Why arbitrary sets of separate calls are insufficient at J

Take the forced output q for the child. The result at J is quantified over a fixed Y (label 0) or over **all** persistent Y (empty demand). Consider the fold calls at the next term slot. A call h is a clause requiring Y on the result of h whenever all its H(Y) inputs pass. Success at J requires that for each eligible Y and world i, if all clauses hold at i and all its successors then the outer result belongs to Y at i.

There are three properties of [H(Y)](../formal/FrontierResearch/ChoiceUnions/Shapes.lean) used in this argument.

1. It is monotone in Y, including when restricted to a cone of future worlds.
2. With Y fixed, all policies in this family agree at each tip. At a varying label we can [change the root alone](../formal/FrontierResearch/ChoiceUnions/Agreement.lean) to make y pass, retaining every tip answer. This allows matching all choices there in either direction.
3. With Y fixed, if an input passes on two pairs of sets it passes on their coordinatewise union. To see this, an A offered by the union comes from one side. A handler passing at the union passes on that side. Every X there remains available, and if P(X) passes on that side it passes on the union. For this last fact every additional Z at a varying label is dominated by the constantly true option already on that side, which covers even an entire simultaneous argument bag. See [Union](../formal/FrontierResearch/ChoiceUnions/Union.lean).

For fixed Y record for every i and h whether the premise of h holds. Agreement of these answers on two pairs suffices to transfer success from one to their union. Indeed if a premise holds on the first, agreement gives it on the second and property 3 gives it on the union. Hence closure on the union implies closure on the first.

For unrestricted Y the record must still use only countably many indices. Fix i and a finite list l of calls. Intersect the persistent assignments which contain the results of l at i and satisfy every clause at every strict successor of i for all policies. The [intersection W](../formal/FrontierResearch/ChoiceUnions/Fold.lean) has these properties by property 1. Record each individual premise at W and i, for every i,l,h. Suppose two records agree and the first pair gives success. Given any Y closed at and above i on the union, choose l to be **all calls at q whose results already belong to Y at i**. Y is among the intersected assignments by property 2, so W is below Y. Any premise true at W on the first pair holds at W on the other, hence on the union, hence at Y on the union by property 1. Thus the call is on l, so its result belongs to W at i. Now W is closed at and above i for the first pair. Success there forces the outer result at W and so also at Y. This is the [general transfer lemma](../formal/FrontierResearch/ChoiceUnions/Records.lean).

These record indices are countable because the worlds, tokens and finite lists of tokens are countable. For each set of strings M take the pair (M, complement of M). Every such pair succeeds if q recognizes disjointness. Two different sets must have the same record by [Cantor's diagonal](../formal/FrontierResearch/ChoiceUnions/Partitions.lean). Their union pair has overlap yet would also succeed. This [contradiction](../formal/FrontierResearch/ChoiceUnions/Upper.lean) rules out q.

### Passage to arbitrary representations

The proof uses properties 1–3 for a single family of fold inputs. The general copy condition follows for **every** T, including carriers with no fold presentation. To generalize the exclusion one needs an observation that cannot be copied with the result path restricted in that way. A possible obstacle is a closed copy of J in an argument subtree. It can test the same disjointness internally without the restriction at its own root. Further nested input families may also violate property 3. The argument has no step replacing a free choice of a predicate inside such a subtree by a countably indexed record.

The actual [Joint and Binary recoveries](../formal/FrontierResearch/ChoiceUnions/Results.lean) satisfy the policy transfer at their own input types, with the same injections for every policy and world. They do not give an H split. No inference is made from their iteration equations to the full law.

The next test is whether independent subtrees can copy the entire family of observations, including correlations that use a choice on the original result path. In particular, can a carrier with several nested folds use an inner fold to restore exactly what the outer fold loses?
