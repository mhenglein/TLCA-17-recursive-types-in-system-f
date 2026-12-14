# Double negation with a free answer atom

14 December 2026 · 17-RIGID · [issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106) · base 4b208dd1e6cd7df44d86dfddaa17401937cf410a

## Result

**Full recursion fails at the standard Mendler iterator type for every field built from arrows and variables, including free type parameters.** It fails for every pair of typed programs there. A carrier is the System F type used to represent the recursive type. This result fixes its form. [Problem 17](../research/problem.md) asks whether *some* finite carrier can always work. That question is still open here.

For example, take A free and write

    F(X) = (X → A) → A
    C    = ∀D.(F(D) → D) → D
    M    = ∀D.(∀X.(X → D) → F(X) → D) → D.

F is positive because the occurrence of X crosses two arrow domains. The following statements all hold at M. See [the combined Lean theorem](../formal/FrontierResearch/RigidAnswer/Control.lean), [review](../reviews/rigid-answer.md) and [checks](../results/rigid-answer/checks.md).

* The ordinary iterator computes on a variable. Even the type of a full recursor has an inhabitant, taken separately.
* A pair of System F terms exhibits C as a retract of M on open terms. M meets both general lower bounds proved below.
* No constructor and recursor together satisfy the required full equation. This does not resolve the existence of a split F(M) ≤ M.

All computation tests use the raw conversion of [SystemF.lean](../formal/FrontierResearch/SystemF.lean), including both β laws and both η laws. The graph arguments only use soundness. No graph equality is used to infer a conversion.

### The two computations

For a proposed carrier T the [source](../sources/icfp99.md) requires term-closed c and r of types

    c : F(T) → T
    r : ∀Y.(∀X.(X → T) → (X → Y) → F(X) → Y) → T → Y

with the following conversion at independent Y, g and p.

    r[Y] g (c p) =βη g[T] id (r[Y] g) p

Iteration drops the map X → T and the argument id on the right. At M, take

    run[Y] g t = t[Y] g
    wrap p     = ΛD. λh. h[M] (λt. t[D] h) p.

Then run[Y] g (wrap p) reduces to g[M] (λt. t[Y] g) p. For the separate inhabitant, obtain a value of A from t by t[A] (ΛX. λf p. p f). Invoke the full step at O = ∀Z.Z. The maps O → M and O → Y instantiate their inputs, and the last argument is constant at the extracted A. [Lean](../formal/FrontierResearch/RigidAnswer/Iterator.lean) checks the iterator law, and [Control](../formal/FrontierResearch/RigidAnswer/Control.lean) checks this inhabitant.

## A restriction at every carrier

[Rule](../formal/FrontierResearch/RigidAnswer/Rule.lean) proves the following for **either** computation, with arbitrary constructor input a, step field f and any number of free type variables. The actual programs can instantiate at arbitrary types. In particular the theorem applies with the required a = F(T) and f = F(X).

1. Start at T with positive sign. Reverse the sign on entering an arrow domain.
2. At a subtree, follow arrow results and universal bodies. If the final variable is free in the original T, skip this subtree.
3. Somewhere on the remaining paths there must be a **negative universal** ∀X.B with a positive occurrence of X in B. Count that occurrence from the root of the whole B, taking shadowing into account.

Consequently a carrier with all its quantifiers at the front is impossible, even with unused binders. A carrier whose final variable is free is impossible too. These are necessary conditions. The step binder of M already meets the condition, since X occurs positively in the argument X → D of its body.

### Proof

Use the [structural tag model](../formal/FrontierResearch/Diagonal/Policy.lean). Graphs are token sets, closed under entailment when used as arguments. A candidate is a predicate containing the empty graph ⊥. At arrows test every closed argument that passes the input. At a universal test each closed type tag i and each candidate permitted by the policy there. The tag is a code of syntax. It does not determine the candidate.

[Choose a tag b](../formal/FrontierResearch/RigidAnswer/Atomic.lean) for all free variables. Use a selector type with no proper closed subtree and with size larger than the two programs and T. A compound operand of either program cannot become exactly b under substitution, even under a binder. Otherwise the filled form either was b already or contains a proper closed subtree inserted by the substitution. Assign the total predicate at b. Read b as an atom in filled syntax. Any subtree ending in b accepts every graph.

Here is the [policy construction](../formal/FrontierResearch/RigidAnswer/Polarity.lean). Apply the three-step test to a filled tag, taking b as the free result. Say a tag qualifies when no required negative binder is found. For a trial policy W add total at every tag. At a qualifying tag t admit all candidates containing the entire interpretation of t under this enlarged W, with b read as total. At every other tag admit all candidates.

This operation is monotone for inclusion of policies. At a positive binder, restricting choices makes the test easier. At a negative binder that remains, the bound variable occurs only negatively, so total is the hardest test. It is present on both sides. Arrow domains reverse the two comparisons. Take the intersection of all policies closed under the operation. Monotonicity gives a fixed point. It already admits total everywhere.

Check substitution separately. At a positive variable hole the assigned predicate includes the required interpretation by the fixed point. At a negative hole the comparison is reversed. It holds because a filled closed tag qualifying at negative sign accepts everything. Following the result path could otherwise end at a binder using its variable positively, which that test forbids. The arrow and universal cases now follow by induction. The size argument is needed when a compound might be read as b. This proves semantic typing for both actual programs. At the literal T, with every free variable assigned b and total, the two readings agree exactly.

Put w = c ⊥ in the model. If T qualified, every candidate at its filled tag would contain w. Use a separate tag ∀Z.(∀X.X → X) → Z, where the inner binder makes all candidates available. Choose the [C099 answer predicate](../formal/FrontierResearch/ArbitraryCarrier/Record.lean) and its step recording the exact tag, first map, recursive function, payload and a proposal containing the carrier tag, ⊥ and w. A record fails precisely at the proposed tag and payload with first map id and a recursive function u taking w to that very record. For iteration the record inserts id itself.

The step passes. At a rejected record the hidden candidate contains w, so u w must pass. But the open computation forces the result on w to be exactly such a rejected record. This contradiction proves the restriction. The earlier two-sided construction at 61f22b7 used bottom at b and proved just the negative-binder requirement. Moving to total permits the stronger statement.

## Why M fails full recursion

[Spikes.noRule](../formal/FrontierResearch/RigidAnswer/Separation.lean) covers T = ∀D.B ending at this D. It assumes two further conditions.

* At each arrow on the result path, run the preceding test on the input starting at **positive** sign, retaining the original binding depth. Each input must qualify.
* After replacing all free variables by a fresh b as above, each proper syntactic subtree that is closed on its own must end in b. This condition is tested for every eligible b. Occurrences of b count as ending in b.

At [M with any arrow-only field](../formal/FrontierResearch/RigidAnswer/Iterator.lean), the only universal in its step is at the root of that input. Its body has no further binder. A closed piece inside the field can only be an arrow expression over b or lie inside b. The latter has no closed proper pieces. The step itself refers to the outer D. These checks allow arbitrary arrow order and repeated variables. The theorem imposes no positivity condition on the field in the *carrier*. Source applications still require a positive body.

### Proof

Use total for all free parameters. Keep only total predicates at labels ending in b, in the sense that they accept all graphs. At the filled carrier tag allow a candidate if it contains w or at least one spike. A spike for label i returns the greatest graph on i, and ⊥ at all other legal tags. Use all rigid closed i distinct from b and the carrier tag and not ending in b. Other labels are unrestricted.

To validate the constructor, [temporarily keep only total](../formal/FrontierResearch/RigidAnswer/First.lean) at one such i too wide for the constructor to supply literally. A compound operand matching the carrier preserves its return at the outer binder. Its interpretation therefore accepts the spike at i. At i itself a compound match is impossible by rigidity and width. Variables already respect the policy. The ordinary typing induction gives w at T with this restriction.

If w failed before restricting i, [one failing path](../formal/FrontierResearch/RigidAnswer/Support.lean) would mention only finitely many selected tags along the result path. Each original input still passes when one label is restricted, by the positive input condition and the comparison from the preceding proof. Choose i outside the finite list and too wide for the constructor. The same failure would persist, a contradiction.

Now type the recursor without the extra restriction. [Every compound operand matching the carrier](../formal/FrontierResearch/RigidAnswer/Transfer.lean) agrees with its literal reading. Each substituted variable hole in a proper position denotes a closed subtree ending in b and receives the total predicate. The whole operand therefore passes w. This does not assume the same fact when typing the constructor.

Use the recording step again. In a rejected record the first map must be exactly id and must take every closed member of its hidden candidate into T. No spike passes T. At its private tag choose the bottom-only candidate for D. Apply bottom at the term arguments and take any available later type choices. The greatest graph stays greatest all the way to D, where it fails. Therefore the hidden candidate has to contain w. This gives the same contradiction as before. The argument works with an unbounded supply of labels because the external answer predicate checks the recorded identity. The step itself does not check infinitely many values. This is where the first map is essential.

## The independent test for a split

The rest of this section fixes F(X) = (X → A) → A. The [open rule implies a split](../formal/FrontierResearch/RigidAnswer/Mendler.lean) at the very same T. For the decoder specialize Y to F(T) and take the step

    ΛX. λj r p k. p (λx. k (j x)).

At X = T and j = id the right side is p by βη. Write e and d for any maps exhibiting the split, with d (e p) =βη p on a variable. The proof allows extra type parameters. Interpret A by any candidate a, other free variables by the bottom-only predicate and all type tags by the unrestricted policy. Let Jₐ be the interpretation of T and E the graph of e. [Reflection](../formal/FrontierResearch/RigidAnswer/Reflection.lean) gives, for every closed graph p,

    Jₐ(E p) iff ∀ closed k. (∀ closed x. Jₐ(x) → a(k x)) → a(p k).

The forward implication uses d and the open equation, the reverse one just e. The tag of A is fixed while its candidate varies.

### A diagonal on the answer predicate

[Logic](../formal/FrontierResearch/RigidAnswer/Logic.lean) proves that the family (a,x) ↦ Jₐ(x) cannot be defined uniformly by a finite first-order formula over closed graphs with arbitrary atoms increasing in a. These atoms can depend on all graph arguments, with no computability restriction. First-order here describes the logical operations *outside* the atoms. The atoms need only preserve inclusion in a. The formula constructors are implication, universal graph quantification, these atoms, and replacement by an equivalent family on closed arguments. Pairing packs the variables. Constants independent of a and hence ordinary negation are available.

Take a proposed formula and put its finitely many atoms in a single table L(a,t,x) with disjoint type keys t. [Oracle](../formal/FrontierResearch/RigidAnswer/Oracle.lean) defines a by simultaneous least fixed point. Use four disjoint record headers. Membership at a table record is L(a,t,x). The other records have the following exceptions, independent of a.

* Reject the negative query for z at the exact constant continuation returning z.
* Reject the question for z at the exact continuation that returns the reply record (z,y,x) on x, for each closed y.
* Reject a reply record (z,y,x) just when a chosen relation R(z,y,x) holds.

Everything else passes. Headers prevent rejection of ⊥. This is monotone in a. The comparisons of whole graphs belong to the external predicate, never to the operations making the records.

By reflection, E applied to the constant function at z tests a(z). At the negative query it tests ¬a(z), since the offending continuation is admissible just when a(z) holds. At the question it tests

    ∀ closed y. ∃ closed x. Jₐ(x) ∧ R(z,y,x).

Indeed the rejected continuation indexed by y is admissible exactly if no such x exists. [Game](../formal/FrontierResearch/RigidAnswer/Game.lean) proves both directions. Choose [four forms of z](../formal/FrontierResearch/RigidAnswer/Connectives.lean) so this realizes conjunction, disjunction, universal and existential graph tests. For example, for conjunction require x to equal the first graph if y is ⊥, and the second otherwise. Both branches have closed witnesses. The functions constructing these tests have finite positive support.

Compile both signs of the proposed formula. At the chosen a its negative gives a closed graph f with Jₐ(f x) iff ¬Jₐ(x) for all closed x. Raw self-application supplies a closed fixed point of f, a contradiction. This uses an untyped graph in a semantic argument. No typed fixed point has been assumed.

### Eliminating some binders

[Coverage](../formal/FrontierResearch/RigidAnswer/Coverage.lean) first stops at any universal where A has only one sign. That entire predicate or its complement can be one atom. For a mixed universal ∀X.B one may quantify over graph-indexed choices for X if a single family works for all assignments and all closed subjects. The bottom-only predicate suffices for a covariant X. When the domains along the result path are covariant in X, try total and the complements of single nonbottom graphs. Enlarge a failing choice while retaining the original inputs and omitting the failing result if it ends in X. Consequently every split needs a mixed binder for which no fixed family of this size suffices. In particular its own variable must have both signs and a negative occurrence within some input on its result path.

[Images](../formal/FrontierResearch/RigidAnswer/Images.lean) permits earlier graph arguments to influence the choice. For ∀X.(U → X) → V(X) with X absent from U and positive in V, take ⊥ and the image of the closed U-inputs under the supplied function. This is the least admissible choice. For ∀X.(X → U) → V(X) with X negative in V, check that the function takes ⊥ to U. Then use its preimage of U on closed graphs, allowing all nonclosed graphs as well. This is the greatest admissible choice. Both constructions preserve first-order definitions under nesting.

At [B = ∀X.(A → X) → (X → A) → A](../formal/FrontierResearch/RigidAnswer/Bridge.lean), a fixed observer can distinguish any one candidate from every candidate differing on a closed graph. For candidate q mark the values in q by a disjoint injection, with a projection back. Interpret A using those marked values, ⊥ and all observer responses except the exact projection and injection pair. That pair passes the two map tests just when the hidden candidate agrees with q on closed graphs. Against a purported graph-indexed list choose q by rejecting the marked graph at position x exactly when that list entry accepts it. Hence no fixed list works. Yet the image construction eliminates this binder and excludes every split at B. The two map types are inhabited and the example pair already recovers constant continuations.

### A real limit of the method

The first-order bound alone cannot exclude C. [Least](../formal/FrontierResearch/RigidAnswer/Least.lean) takes the least candidate U closed under the double-negation test with identity as its algebra. It satisfies reflection in both directions. For the reverse closure use the closed inputs passing the test at U as a new candidate. The same diagonal therefore excludes a first-order definition of U.

There is a graph reduction from U to C, independent of a. Ignore the type tag and use

    L t g = g (λk. t (λx. k (L x g))).

For every algebra g into a candidate X, the inputs t for which L t g belongs to X form a candidate closed under the test. Conversely choose X = U and g = id. [Expansion](../formal/FrontierResearch/RigidAnswer/Expansion.lean) proves L t id = t on closed graphs by induction on the size of the token being tested. At the finite argument generated by the domain of a token, only domain members of its generators matter. Both descents strictly decrease size. At ground these lists are empty. This proves graph equality only.

A typed open retraction C ≤ M sends u to ΛD. λg. u[D] (g[D] id). In the other direction give m[D] the step ΛX. λf p. h (λk. p (λx. k (f x))). At the identity the extra abstractions disappear by η. Membership thus reduces from C to M, and M also escapes the first-order test. This explains the need for the independent argument about the full computation.

## A second family of full-law exclusions

[Specialize](../formal/FrontierResearch/RigidAnswer/Specialize.lean) substitutes a closed type for A without losing the free result Y or shifting the step field incorrectly. For C, substituting I = ∀Z.Z → Z leaves only I as a closed proper subtree. [Boundary](../formal/FrontierResearch/RigidAnswer/Boundary.lean) applies the existing exact solution for I.

[Components](../formal/FrontierResearch/RigidAnswer/Components.lean) gives a different criterion. Let T be closed. At each negative universal of T require the domains along its body's result path to be covariant in the bound variable. For each **proper** subtree closed on its own, require this domain test at both signs of binder. Also require that each binder in such a subtree uses its own variable at only one sign. This includes arbitrary arrow combinations over O in either position. The root need not be uniform. Then the full computation is impossible.

[Bounds](../formal/FrontierResearch/RigidAnswer/Bounds.lean) lists all strict subtrees. At a listed tag try a single graph bound, meaning the candidate of all its subgraphs. Elsewhere try every closed graph bound. At an arrow, a token is allowed if fitting its finite domain inside the input bound implies that its result token is in the output bound. At a universal use the matching type codes and try the indicated bounds. Iterate the simultaneous update starting with empty graphs. An update looks up a previous bound only under a type application, on smaller observations. Ground is the exception. It is absent from every iterate by choosing an unlisted tag with empty bound and following the result. Thus any two sufficiently late iterates agree at each token. Their pointwise limit is closed and solves the whole system, without a polarity assumption on arrows.

[Principal](../formal/FrontierResearch/RigidAnswer/Principal.lean) proves exact agreement on closed subjects for the uniform fragment. At a free tag, the extreme choices of empty bound and greatest bound suffice there. This argument does not extend to arbitrary mixed binders. At the carrier tag add the existing C031 requirement of accepting w or the greatest graph. The two domain tests preserve agreement at every closed component under this change. A simultaneous comparison for literal and substituted types on closed arguments then justifies even compound matches at the carrier. The C031 probe gives the contradiction.

## Remaining question

These tests do not cover all finite T. In particular a mixed positive binder inside a step argument can defeat the failure transfer, and proper closed components can have genuinely mixed binders. The existing [C032 counterexample](../research/claims/C032.md) cautions against simply dropping the restriction on positive binders off the result path. Can the use of the *same* identity in the recording step be preserved while changing one of those nested choices? No claim about priority or about arbitrary System F representations follows from these proofs.

## Investigation log

The following plans record the order of the tests. The results and limits above supersede the tentative statements.

### Route before implementation

Hold A free and put F(X) = (X → A) → A. The [source rule](../sources/icfp99.md) at carrier T(A) would give a retraction. Take the step at answer F(T) sending X, j, r, p to λk. p (λx. k (j x)). At X = T and j = id, term βη gives back the open p. Two arrow domains make X positive. There are no nested fixed points in this test.

Ask whether any finite T(A) admits this retraction. In the structural graph model, let A range over all candidates at a fixed tag and let J denote membership in T(A). Write e for the hypothetical encoder. The open equation and typing would imply, on all closed graphs p,

    J(e p) iff every closed k with A(k x) for every closed x in J gives A(p k).

Use A to distinguish exact continuation graphs. A constant p can test A(z). Reject a marked pair of z and k exactly when k is constant z, to test the complement of A(z). In other disjoint records try to encode the following operation for any preassigned relation R.

    J(e (probe z)) iff for every closed y there is a closed x in J with R(z,y,x).

Use this to combine tests by conjunction, disjunction and quantification over closed graphs. Try to compile the test and its negation through arrows. The programs performing the tests must be graph operations with finite positive support, even when the external predicate is arbitrary.

For a type with A of only one sign, one of its membership predicate and its complement is monotone in A. Reserve another set of records in A for the monotone directions of all these predicates, selecting A by a simultaneous least fixed point. Try to derive a contradiction by feeding a graph reducing the complement of J to J into its own argument. Check the boundary at quantifiers with mixed signs, the fixed-tag assumption, and a positive control with the interpreter of the body held fixed at just one answer.

### Extending the test under a quantifier

The first proof at 3a4d044 stops when A has both signs under an outer universal. Test a stronger statement. No first-order formula over closed graphs with arbitrary atomic predicates monotone in A may define the whole family J(A,x), uniformly for all A. Use pairing to treat any number of graph arguments as one. Encode finitely many monotone atoms in a single table. Use implication and universal graph quantification as the logical basis, with arbitrary A-independent predicates among the atoms.

This would allow an arbitrary family of candidate predicates indexed by closed graphs to witness all the failures at a binder. It must work uniformly before choosing A. In particular test the bottom-only candidate for a covariant bound variable. When all its immediate input types are covariant on the result path, try all complements of single nonbottom graphs plus total. Do not assume this covers the mixed cases. Seek an explicit family where every fixed set of this size misses some A.

### Witnessing a failure with a choice depending on the argument

At ∀X.(A → X) → (X → A) → A one can pin an arbitrary candidate for X by the two maps. A fixed graph-indexed family cannot cover every assignment. Test whether, after seeing the first argument f, it suffices to take just bottom and the values of f on A. This would remove the binder from the first-order test. Try both directions in general, taking the smallest admissible X at (U → X) → V(X) for increasing V, or the largest at (X → U) → V(X) for decreasing V. In the latter case remember to test g(bottom) separately. Allow U and V to nest previous eliminations.

### Can the logical requirement alone settle the problem?

Try the Church type C(A) = ∀X.(((X → A) → A) → X) → X. It has one mixed binder. In the graph model let M be the least candidate closed under F(X) = (X → A) → A, using identity as the algebra. Then M should satisfy the reflection equation for the raw identity. To reduce M to membership at C(A) try the raw graph

    L(t)[i] g = g (λk. t (λx. k (L(x)[i] g))).

For every admissible algebra g, use induction on M to prove forward membership. For the other direction take the identity algebra at M. Check whether its induced infinite expansion agrees with t on every token, including the ground token. At a finite argument generated by a list of tokens, only their strictly smaller domain tokens need to be preserved. If the reduction works, the logical lower bound will hold already at a finite type. It would give no typed encoder. Test this point separately.

### Testing the full computation separately

Specialize the free answer to I = ∀Z.Z → Z. The only proper closed subtypes in the resulting Church carrier should be I. Check both signs with the existing ProperSubtree.Interval theorem. For the conversion, bind the fresh result Y and then A, specialize A first, and restore Y. Prove the index calculation under arbitrary binders. This part should work for arbitrary closed substitutions and carriers before inspecting their shape.

### Larger proper components

Replace A by O = ∀Z.Z instead of I. A closed argument of a type application can now coincide with a whole function type over O, with components of both signs. Try to solve all the corresponding equations at once. For a graph bound B, take the candidate of all subgraphs of B. Arrow tests between these candidates can be read one token at a time. At restricted labels use a current approximation for the whole assigned candidate. Elsewhere try every closed graph as a bound. A uniform binder (its variable has just one sign) only needs bottom or total at a free label.

Each lookup in the table is under a type application, so depends only on smaller tokens except at ground. At ground use a free label with the bottom-only choice and follow the result spine. Check stabilization independently of arrow polarity. Retain exact agreement on closed values at every listed component. Use both signs of the existing diagonal transfer test there, only the positive test at the whole carrier. Test the scope on an arbitrary prenex type whose outer variable occurs, and falsify unrestricted principal bounds at a mixed binder.

### A different test on the whole carrier

The token construction leaves a problem when an unused prefix exposes a mixed closed suffix. Try treating the carrier and all its pieces in the same policy. Use a fresh rigid tag b larger than every type operand and the carrier. Give b the bottom-only predicate. In filled types read b as an atom. At types with only positive universals admit every candidate above their interpretation. Dually, for only negative universals admit every candidate below. Both clauses apply to simple arrows over b. Other tags are free. The update on policies should be monotone. Check that the ordinary interpretation of every actual type operand obeys both clauses when its tag is computed by substitution. For the carrier itself all free variables are assigned b, so the two readings should agree exactly.

If this works, the candidate at the carrier tag has to contain the value of the constructor on bottom. Try to ask the recursive call for this value solely by the type tag, ignoring both the first map and the payload. Test the open law with arbitrary extra type parameters and with a vacuous prefix. This would impose a negative universal even for iteration with the explicit hidden type.

### Which negative quantifiers matter?

The two-sided proof at 61f22b7 works for all positive carriers. Try a stronger condition. Assign all free variables the total predicate at b. Any subtree whose result is a free variable now accepts everything. For a remaining negative universal whose own variable occurs only negatively, total is the hardest choice. Try to keep total at every tag, with just the lower constraint. The upper constraint should follow automatically since at negative types the result must be free or under a binder in which a positive occurrence is forbidden. Check that a negative universal returning its own variable, such as the hidden choice in the standard iterator, is not accidentally eliminated. Also test a hidden variable used positively inside a function domain.

### Separating the Mendler iterator at an open type

The actual Mendler iterator carrier M(A) = ∀D.(∀X.(X → D) → ((X → A) → A) → D) → D evades the preceding test. The variable X occurs positively in the step. Test all constructors for the full law on this same carrier. Combine the arbitrary-carrier recording step with the finite tag probes of C032. A label ending in the fresh atom must use total. At the carrier label require the constructor on bottom or one of the probes. Temporarily limit one probe label to total, type the constructor, then remove the limit using finite support. To type the recursor compare every matching compound with the carrier. Require every closed proper subtree of the filled carrier to end in the fresh atom, so a substituted hole has the total interpretation. A rejection at the record step forces the first map to be the exact identity. This rules out every probe alternative. Keep the genuine iterator as a positive control.
