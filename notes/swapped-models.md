# Interchange two lower interpretations

14 December 2026 · 17-ARBITRARY · A116 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7699497806) · base 02a176eb58897b0a9f717fb8291ab76e05f238a3

## Proposed route before implementation

This is a candidate obstruction to **every** finite representation. It requires verification. Keep H(T) = ∀A.(∀X.(X→T)→(X→A)→P(X)→A)→A, P(X)=∀Z.Z→X. The full Mendler law at H gives an open split H(T) ≤ T by C100. Aim for a contradiction using only this split.

### A finite stack of graph interpretations

Start at depth zero with the ordinary graph model Tags. Values are closed graphs. Type arguments are numerical tags, with zero for compound type operands and the actual argument for a type variable. At each new level a raw value consists of the preceding tuple and one more graph. The preceding tuple is evaluated as before. The new graph takes as argument the **whole** tuple supplied, from bottom to top, one curried argument per level. Abstraction over a variable abstracts all those graphs. Type and term applications behave the same way on raw values. Type tags can be all zero or zero at every lower level and one fixed private nonzero tag at the current top. Fresh variables can take either. Substitution and both η laws must hold on all closed tuples, including the empty sequence of prior levels. One way to see this is to expand every binder to one binder per component, using the appropriate prefix for every application in a lower component.

At zero a candidate is a predicate containing bottom. A policy allows all candidates at tag zero and some at the private tag. At a successor a candidate consists of **two** preceding candidates plus one new predicate containing bottom. A pair of policies at this level uses the very same two lower interpretations, called left and right. In either policy the lower tuple must satisfy **both** lower interpretations, with the left projection of each candidate used in the left interpretation and the right projection used in the right one. The top component must satisfy the new predicate.

For arrows at each level, test the top graph on any tuple passing the domain, requiring just top membership of the result at the codomain. For a universal test the top graph at every allowed tag and candidate. The predicate for a variable is the top predicate in its assigned candidate. The interpretation of a compound as a candidate assembles the two lower interpretations on the projected assignments with the current top predicate. In particular the lower test on a term is always the old test with the appropriate projected environment. Each compound operand has tag zero, where every candidate is permitted. Every outer type argument projects to the zero tag below, so both lower interpretations permit the projected assignment. This last assertion does not restrict the lower interpretation of a universal type, which still quantifies over **all its own** allowed choices.

### Agreement increases

Equip a pair of interpretations at level n with an involution on candidates preserving their top predicate. At zero this is identity. Suppose the pair agrees on all types of size ≤ n on assignments related by the involution, for every tuple. At the next level interchange the two lower candidates **and apply the previous involution to each**. Keep the top predicate. Give one new policy an arbitrary private candidate and the other its image. The zero choices are paired bijectively.

Then the new pair agrees on all types of size ≤ n+1. Induct on the type. Under an arrow the domain has size ≤ n, so the two old lower conditions are exchanged by the old theorem, even on open types. The new top condition on the domain and on the codomain agrees by structural induction. For a universal use the bijection on the choices. Variables have the identical top predicate. Check that agreement covers every component needed by the next application, since the lower tests are conjunctions on the very same tuple. A rank counting only descents into arrow domains would also suffice.

### Preserve a difference

At depth zero choose total and bottom-only at the private tag. For any closed T take the graph returning a fixed nonbottom at its final variable when all type arguments on the result path have the private tag, returning bottom at any zero tag and ignoring all term arguments. This passes on the total side and fails on the other. More generally an initial difference at T is all that is needed.

At level n suppose z passes T at just one of the two interpretations. Put the next private candidate's **lower** test for A equal to everything except z on the side where z fails T, and total on the other. Here z denotes the top graph. Use all-total candidates further below. At the next policy the two roles are exchanged. Consider the lower handler k of the H body, whose top graph returns the top of j applied to the bottom tuple, ignoring X,r,p, with bottom further below. With the exclusion on the side where z fails T, k is legal in both lower interpretations. With the exclusion on the side where z passes T, k fails. Indeed take j with constant top z and bottom below, and r,p bottom. Check all lower obligations, the two shifts of T, and that the new top of k is nonbottom.

Give the new private candidate top predicate everything except the top graph of k. A new graph at H(T) returns the top of the supplied **lower** handler at the private tag and bottom at zero, with bottom at every lower level. It fails on the first side by using k with topmost argument bottom. It passes on the second because no lower tuple with this top graph can pass the lower handler test. Crucially, the test at any one level only looks at its own top graph, even when its domain checks a whole tuple.

Carry this difference from H(T) back to T using the same encoder in both interpretations. An open inverse reflects full membership of the whole tuple by ordinary typing and conversion. To continue the induction we need a difference of **top predicates**. All lower components of the input are bottom, so all lower components of the output pass on both sides by typing the encoder there. The two sides may exchange roles each time. Use the environment of all-total candidates, preserved by the involutions.

If these steps hold, iterate past the size of T. Agreement and disagreement at T are incompatible. Check every implication against recovery plus iteration, the finite two-layer example in C111, and the possibility of open type parameters. Recheck the source problem, positivity, law and imported assumptions independently. No conclusion until these checks have been done.

## Failure of the proposed agreement and revised objective

The passage from top to whole membership in the proposal is false. Two separate falsification attempts found fixed counterexamples with free variables.

At the leaves take the private choice total on the left and bottom-only on the right. Put U(Y) = ∀B.B→Y. For Y assign total at every left leaf and bottom-only at every right leaf, with bottom-only above. Interchange sends each leaf across to the opposite assignment. The graph that returns its argument at the private label and bottom at zero passes U at every leaf before the interchange. Supply bottom higher up. Afterward every passing tuple at U must send a fixed closed nonbottom argument to bottom at the private label by the left leaf. Thus the top graph applying that observation to the bottom component of its input changes membership already at U(Y)→Y, regardless of depth. With the private candidate chosen to be this profile, a guarded outer universal closes the example. A dual test takes ∀B.Y→B and uses one exceptional left leaf.

This does not yet address the **particular** private profiles needed in the difference proof. It does refute the blanket open induction because arbitrary profiles are permitted at zero. The problem is projection onto a much earlier component of an input through a single arrow.

Revised route. Check the difference direction at arbitrary depths, including unrestricted substitution. Work with infinite sequences of graphs, using only a finite prefix in each application. A candidate is a tree of predicates indexed by finite bit strings, consulted only up to the current depth. At a variable its full condition tests every descendant. At a compound type assemble the predicate at each path from the local interpretation there. A pair of policies used as children has the same effect on both sides, and changing only the root private choice interchanges the two exclusions.

Then locate precisely how an arbitrary finite T would have to transmit the difference. Starting with a disagreement at the root, follow a single chain of subtypes. At an arrow either the result already separates, or an actual input differs in some domain test, possibly at an earlier component. At a universal move use the interchange on the candidate. If only immediate predecessors are inspected this forces a strictly longer path than T contains, so a shortcut to an earlier level is compulsory. Check which free assignments can cause such a shortcut. A theorem exposing the need for such a shortcut does not by itself exclude it. Test the shortcut independently and keep the original question open.

## More precise target for the shortcut

The first-map test gives more than the planned transfer. Given two lower plans and any two candidate predicates Q₀,Q₁ on their respective top graphs, one fixed graph must pass at the parent just if some lower T has a closed member outside its Q. In particular we can encode arbitrary binary decisions from level to level. At height zero give the private choice total or bottom-only to record the bit at a leaf. At an internal node omit the specified graph for the preceding level on the side selected by its bit. Take total on the opposite side. The graph at each height is independent of all bits. It must read the leaf reached by following the bits.

Specialize to the two plans of height n whose initial bits differ, with the left subtree always the plan of height n−1 with initial bit false and the right subtree always the one with initial bit true. These plans differ only at the root. Compare top membership under assignments obtained by interchanging both branches recursively at every address, i.e. complementing every letter of every address. At a universal the two choices correspond bijectively, at an arrow a difference can descend either to its codomain or to one of its domain conditions. For the latter match each address with its complement. This keeps the assignment correspondence at the new level. A difference cannot stop before height zero.

For any bound m ≥ 1, take n larger than m times the maximum number of arrow domains on any path through T. At some arrow a passing argument on one side fails at an address of length > m on the other. At this address the passing side also passes, and both plans have the same subtree. At the complementary address the passing side passes with the failing assignment but the opposite subtree. Thus the very same closed graph on a proper domain passes at two opposite corners of a table of plans versus assignments and fails at a third. The two assignments can differ only because of an earlier choice at the zero tag. Any private selection projects to total after two steps. The desired result should exhibit both the size of this jump and the failure of this rectangular implication, rather than merely the possibility of jumping.

## What is established

The [public theorems](../formal/FrontierResearch.lean) beginning with `swapped_` are Lean results. They give a necessary condition for arbitrary closed T and precise counterexamples to the first attempted proof. The condition uses the same encoder at all heights. There is no general impossibility theorem here.

### Where the observations live

The [row model](../formal/FrontierResearch/SwappedModels/Row.lean) uses one graph per natural number. Component n of an application feeds the graph at n the arguments at n,n−1,…,0 in this order. Abstraction curries those arguments. Evaluation at a prefix supplies bottom for unused coordinates. [Dependence on that prefix](../formal/FrontierResearch/SwappedModels/Meaning.lean) and [conversion](../formal/FrontierResearch/SwappedModels/Sound.lean) justify this convention even on free terms. Both η rules are sound.

A plan W specifies at each bit string the candidate permitted there at the private tag. A candidate is itself a tree of predicates containing bottom. At height n, a path p of length at most n tests coordinate n−|p|. A local variable looks up the predicate at the current root. An arrow tests all valid rows with **every** domain condition at the current root and below. Its output is tested just at the current root. A universal accepts the all-bottom tag with arbitrary candidate or a private tag with just one choice. The latter tag is nonzero only at the current coordinate. Consequently every permitted type argument is permitted below. The full interpretation repeats the current test at every descendant with the shifted plan and assignments.

The [substitution proof](../formal/FrontierResearch/SwappedModels/Typing.lean) gives a tree at a compound operand, including the interpretation of that operand under every projection. The numerical tag there is all bottom. There is no restriction on syntactic instantiation. Let J(n,W,t) denote the top predicate in the initial environment of all total predicates. A typed split preserves and reflects whole membership on valid rows by applying the decoder and using conversion. On a graph placed just at n, with bottom elsewhere, this gives an equivalence of **top** membership. The lower components of the encoded graph already pass since the input is bottom on each of those prefixes. This isolated-input qualification matters.

### Any two lower tests

Use arbitrary lower plans R₀,R₁ at height n and arbitrary candidates Q₀,Q₁ on individual graphs. Give the private choice at height n+1 the two child predicates Q₀,Q₁ and total below. At its own root it excludes the graph

    kₙ[X] j r p = (j applied to the bottom tuple) at coordinate n.

This graph acts at height n. It is nonbottom, for instance on a constant first map. At the child b it passes the H handler test exactly when **every closed member** of J(n,Rᵦ,T) belongs to Qᵦ. For sufficiency, the first map can be used on the bottom tuple. For necessity, its top can return any such member constantly. Use bottom below, which passes at all remaining tests. Both r and p can be bottom. This is the place where the first map into T is used.

The probe at height n+1 returns its supplied handler's component n at the private tag and bottom at zero. It fails exactly when both inclusions hold, since then the handler consisting of kₙ alone at coordinate n passes. Conversely any legal handler giving the excluded graph must pass both tests with exactly that component. Apply top reflection to the probe. Thus [one graph](../formal/FrontierResearch/SwappedModels/Reflect.lean) at T detects failure of either inclusion, **uniformly** over both plans and predicates.

### A bit at an arbitrary distance

At height zero either use total or use bottom-only at the private tag according to one bit. [One graph for any closed T](../formal/FrontierResearch/SwappedModels/Initial.lean) reads this bit by the result-path construction above. At height n+1 use the encoded probe. At the side b chosen by the current bit, exclude just the graph at the previous height. Leave the other predicate total. The previous graph is nonbottom since it must fail on the all-false tree. The two-inclusion equivalence therefore reads the answer from side b. [Induction](../formal/FrontierResearch/SwappedModels/Pointer.lean) works for every height and all bit assignments simultaneously. The graph at a positive height is the encoder applied to the new probe, independent of the bits. The induction chooses the policies, not a sequence of syntactic data supplied to the encoder.

### Actual jumps and the weaker path condition

Let d(T) count the largest number of arrow domains entered along a path. In the two special plans in [Exchange](../formal/FrontierResearch/SwappedModels/Exchange.lean), changing the initial bit changes the answer, with the same child policies on both sides. Exchange a candidate by complementing **every** letter of the path to each of its predicates. This interchanges the root choices, including the free numerical label. Above height zero the [failure trace](../formal/FrontierResearch/SwappedModels/Trace.lean) has the following possible steps.

* At a binder take the actual failing choice and the exchanged candidate in the passing test. Apply the same raw type argument.
* At an arrow take an actual passing argument in the failing test, on which the output fails. When that argument also passes on the other side, continue at the result.
* Otherwise follow an address p where the argument fails in the opposite domain. Its test at the complementary address on the passing side uses the same graph component. Exchange therefore relates the two new assignments. This step consumes |p| units of height and enters a proper domain.

Variables cannot separate the tests at the current root. Consequently n > m d(T) forces a domain step of length > m. The inductive Trace records the prior differences, inputs and failing outputs leading to this step. It is a trace of semantic membership tests, not an evaluation trace of a syntactic term.

For m ≥ 1 the [projected result](../formal/FrontierResearch/SwappedModels/Rectangle.lean) records a particular obstacle at that domain. With local height h, bit j, assignments σ,τ and graph z, the observed conditions are

    pass at (!j, exchange σ, z)
    pass at ( j, τ,          z)
    fail at ( j, σ,          z).

The first line uses the complement of p. The second uses p itself, since both parent plans have the same subtree at every nonempty address. Thus the rectangle uses **exchanged coordinates** for the opposite row. The first and third raw assignments need not be identical. Some free variable of the domain has different projections under σ and τ. It came from an earlier **zero** choice because all private choices are total below their two immediate children. This accounting of tags and domains is weaker than the trace, since it forgets the preceding failing observations.

### Falsification tests

[Control](../formal/FrontierResearch/SwappedModels/Control.lean) proves the open counterexample described earlier, using these very same two plans. It also checks the weaker path condition at ∀Y.(∀B.B→Y)→Y for every jump bound. C100 excludes every H split at that type. [Readers](../formal/FrontierResearch/SwappedModels/Readers.lean) checks the path condition in both actual packages Joint.N and Binary.N. At their common two-way field choose the private-tag graph returning g ⊥ using g:Y→B, with the other arguments ignored. At a leaf with both assigned predicates bottom-only it returns bottom. At a leaf with both total there is no constraint. At a leaf with Y bottom-only but B total take g constantly nonbottom. This detects the assignment change across the entire jump. These controls supply no trace starting at an encoded probe.

Can one transfer a failure while retaining precisely the observations the decoder needs from an actual encoder output? Such a result would have to use the linked root and intermediate tests. A general prohibition on long jumps is false.
