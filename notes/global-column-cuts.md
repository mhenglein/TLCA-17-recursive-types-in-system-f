# An obstruction for every finite System F carrier

[Exact source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-column-cuts.md) · [Probe files and dependencies](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/988501ac1bbb4b3364cc9a36d063fc9e07914399/experiments/global-projection) · Run the probe commands from the root of that pinned checkout. The historical branch contains other material outside this proof.

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7737687108) · local base 27058b7e8fa38ce942ef57b4b6c6f255f8ac6674, main fe58fdf.

**Ordinary proof, independently reviewed locally.** This gives a negative answer under [the stated interpretation](../research/problem.md). The new point is a comparison at a cut in the open identity. The three [Lean checks and the H readback](#what-lean-checked) cover specific parts only. The general result has no kernel verification.

**How to read the proof.** The [two conservation statements](#two-conservation-tests) compare signed counts of type arguments. The first applies when two variables can be tested together. The second applies when the other variable is bound deeper inside an argument. [The word comparison](#deriving-the-word-comparison) explains why this suffices. The [semantic tests](#a-small-semantics-for-the-two-tests), [extra argument](#transmitting-a-marker-for-a-later-binder) and [game](#the-game-at-a-cut) prove those statements. The earlier notes linked for context are unnecessary for the implication from the full law to the contradiction.

Verification and [correction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7738655632) on local c488ba7, with main rechecked at d36aa20. The [older individual-transfer assertion](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-attachments.md#two-consequences-and-a-limitation) is false. Its counterexample and the role of initial supplies are [below](#a-cancelling-pair-on-an-unentered-root).

## Statement and route

Write U ≤ V when there are System F terms e:U→V and d:V→U with d(e p) =βη p at a fresh variable p:U. Neither program has access to p except through its indicated input. The types here are closed and finite. We even allow b:O with O=∀X.X. In particular defaults of all types are available. Set Z(X)=∀A.(X→A)→A.

The claim is that **Z(S) ≤ S is impossible for every S**. The body is positive, with the free X under two domains. It is allowed by [Mendler's rule](../sources/mendler.md). A constructor c:Z(S)→S and a recursor

    R : ∀B.(∀X.(X→S)→(X→B)→Z(X)→B)→S→B
    R[B] g (c p) =βη g[S] id (R[B] g) p

would give the forbidden split. For d use R[Z(S)] on the step taking X,j,r,q to ΛA.λf:S→A.q[A] (λx:X.f(j x)). At p a variable the result of d(c p) is p by the equation and both η rules. Free type parameters in a proposed solution can first be specialized to O. This does not address every individual positive operator, notably the separate reader test.

We prove monotonicity of a finite word, in an order allowing infinitely many strict increases below one word. The [height-one proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-transfer-matrix.md#a-descent-the-counts-alone-miss) fails in general because earlier calls can serve more than one later request. The [previous column test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-attachments.md#a-separate-type-at-each-crossing-even-on-repeated-use) can charge a later crossing to several earlier arguments. We keep only the **unentered** arguments at a cut. Then a later crossing belongs to exactly one. We must justify changing the argument tests even when the consumed calls conveyed private data. The [finite iterator](../research/claims/C028.md) and the two readers are essential controls.

## Two orders on the groups of a type

Read the result spine of a type to its terminal variable, recording all universals and all arrow domains in order. Each domain is a child with its own spine. Use distinct bound names and keep **even vacuous variables** as singleton groups. They have no directed edges. This convention simplifies the proof at the last letter.

* Group the variables bound on one spine by co-occurrence free in a child, taking transitive closure, with singletons. A child mentioning a local variable belongs to its group.
* Write H▷G if G's spine lies anywhere within a child belonging to H. The root of the child is allowed. Write H→G when a variable of H occurs free in a child belonging to G, with H on a strict ancestor spine. This implies H▷G.
* Write l(H) for the largest number of groups on a → path starting at H, including H. Take all signs. For each chain G₁▷…▷Gₙ take the word l(Gₙ),…,l(G₁) in **reverse** order. Let w(T) be the lexicographic maximum, allowing the empty word, with a proper prefix smaller.

In Z(S) a new leading singleton has l=1. Its only child S→A belongs to it and contains every old group. No child belonging to an old group mentions A. Appending a final 1 respects the order on words of positive integers, including the proper-prefix case. Hence w(Z(S)) is w(S) with a final 1 appended. We will show U ≤ V implies w(U) ≤ w(V).

Here is the combinatorial goal. A source chain should have corresponding target groups H₁,…,Hₙ with

    Hᵢ = Hᵢ₊₁  or  Hᵢ▷Hᵢ₊₁,
    l(Hᵢ) ≥ l(Gᵢ), strictly if i>1 and Hᵢ = Hᵢ₋₁.                 (1)

Collapse consecutive equal groups and compare from the end. Up to the first repeated block every comparison is favorable. At the last member of a repeated block there is already a strict increase, so an omitted entry cannot hurt.

### The body H and the reader control

This also excludes the body in [C100](../research/claims/C100.md). Put

    P(X) = ∀B.B→X
    H(S) = ∀A.(∀X.(X→S)→(X→A)→P(X)→A)→A.

The full law for H gives H(S) ≤ S. Specialize at H(S) and use the step

    ΛY.λj:Y→S.λr:Y→H(S).λq:H(Y).
      ΛA.λk.q[A] (ΛX.λf:X→Y.λu:X→A.λv:P(X).k[X] (λx:X.j(f x)) u v).

At Y=S and j=id this cancels by βη on every open q. There are two ways to apply the obstruction.

* The [open split Z(S) ≤ H(S)](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-cps.md#one-argument-with-two-separate-lower-bounds) uses only b:O. With I=∀R.R→R and i=ΛR.λx:R.x, send p to ΛA.λk.p[A] (λs:S.k[I] (λ_:I.s) (λ_:I.b[A]) (ΛB.λ_:B.i)). Send h back to ΛA.λf.h[A] (ΛX.λj r q.f(j(q[I] i))). The composite is p by βη. A split of H(S) would therefore give one of Z(S).
* Directly w(H(S)) ≥ w(S) appended with 1,2. In X→S the extra first domain X belongs to no group on that spine, so the old chain and its lengths persist. The new X group contains that child, has length one, and is reached from A via X→A. The group at P(X) has only the term child B, with no incoming directed edge from X. Thus A has length two. Prepending A and X to a maximizing old chain proves the bound. It need not be exact, since a shorter chain may give a larger word.

For the reader, w(P(S))=w(S) for closed S. The new B has only its own term child B. It is unconnected to the old groups even on the same spine, and every closed S already has a nonempty word. This explains why both reader controls can pass. Under the convention that **strict** positivity forbids all domain occurrences, the two domains above the parameter of Z and H put both outside that stricter class. The [source definition](../sources/icfp99.md) permits both. No impossibility for the strictly positive fragment alone is inferred.

## A finite traversal with separate arguments

Use β-normal long programs, entering a term argument by lookup with its original environment and delaying substitutions. Follow the entire η expansion of the open identity at U. To visit one spine introduce its fresh parameters, compute the required neutral head and its full argument list, then recursively visit each term argument with its corresponding newly introduced term variable as required head. Call the work from introduction through exposure of the head one pass. The type arguments at that head are the introduced variables literally. These tests need only the [usual normalization and confluence facts](../sources/child-transform.md#normal-forms). Normalize each program separately for β and expand at expected types down through arrow and universal introductions. At an atom follow the head declaration and its successive instantiations to expand the actual term arguments. The extra η expansions on fresh variables terminate by descent in their types. For the composite, β termination applies to the open typed terms with their fresh inputs. Alternatively to invoking uniqueness of long forms, use the [raw encoding below](#a-small-semantics-for-the-two-tests) with the fresh inputs still variables. At atomic result the weak head must be neutral. Its raw head and argument count agree with the required free neutral by untyped βη confluence. The declaration gives each next argument sort. At a type operand no compound code converts to a fresh variable, so these are the prescribed bare variables in turn. The term arguments are again raw convertible to the required variables, and the argument types determine the next strictly smaller exterior tests. Conversely passing the whole traversal gives the typed identity by β and both η rules from the leaves up. Each branch is followed with unshared substitutions. A cut below is just after one pass, with no descent yet at that head.

The parties are the encoder E holding p and the decoder D starting with a variable for the interface V. Fresh introductions at the root of U are on D, the required head on E. Taking an argument of a required head exchanges the roles. Introductions at V start on E, the matching operands on D. Taking a term domain again exchanges the roles. Record each opening of a public spine of V with its preceding public ancestors, the openings supplying the term references used to reach it. This keeps the ancestry of a stored reference even when looked up from a different context.

For precision the machine has a current term with a lexical environment and an ordered list of pending operations, next first. A term operand on that list is syntax with the environment where it was pushed, called a closure. A type operand retains its type environment. Bindings record **executions**, even if the same syntax is reached again. The operations are as follows.

1. At an application push the operand and continue with its function. At an introduction take the first operand of the corresponding sort, extend the local environment with it and continue in the body.
2. At a bound head jump to its saved closure with the pending list intact. Restore its environment. No operand is evaluated by being pushed or bound. Thus the environments of a newly formed closure refer only to earlier bindings.
3. For a pass, supply the telescope of fresh exterior arguments as the initial pending list at its chosen argument closure. Stop at the required exterior variable. Keep the closures on its list unchanged for starting the child passes. Distinct child passes start from this common snapshot. Chronology on a branch includes only its ancestor passes, even if another child was visited first in constructing the whole tree.

These are β steps with delayed substitution. One can unfold all environments by induction on creation time. Each application or lookup then just refocuses the same expression, and each introduction consumes one β step. Between β steps the focus goes to a proper subexpression of the unfolded head or follows a finite chain of older assignments. This accounts also for termination with unevaluated arguments.

### Separate entries

We may work with finitely many public roots, each a copy of V with repeated domains, with each public term entry used at most once in the *whole* traversal. Here is the [unrolling argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-attachments.md#distinguishing-actual-calls-in-3). Take k larger than the total number of delayed lookups. Expand all types in both programs, including private operands. Preserve variables and universals and turn each arrow into k arrows with the expanded domain followed by the expanded codomain. This commutes with type substitution. Give each term binder k names. Each application supplies k independently generated versions of the argument. Each variable occurrence selects one name. Give the decoder k public inputs with separately generated encoders.

At U insert the old input into the expanded type and project the answer back. At a variable these maps are identity, at a universal forward the variable. At an arrow the insertion takes k inputs and uses the first, projecting it for the old function, then inserting the result. Projection takes an old input and sends k copies of its insertion, then projects the result. Thus at surviving neutrals follow the first argument copy for each child, with the indicated maps. After type substitution a map at a variable stays identity. At the outside heads only fresh variables are transmitted.

Make static selections as follows. Each lookup into delayed code uses an unused index for that binding. Generate a term argument copy on first entry. The initial decoder expression is entered once. Within an entered piece the function part, introductions, and type applications on its head route are followed once. To enter an unevaluated argument one has to select it at a lookup, or descend at a surviving neutral. The latter application has no term binding for a lookup and each indicated child is traversed once. The exterior wrappers expose fresh neutrals and do not evaluate an old term argument twice. Thus a piece never needs two prescriptions. This is induction in order of generation, carrying the entire list for each captured binding. Fill unused copies at their types by long defaults, taking b at the terminal variable after all introductions. The resulting ordinary terms have the original head calculation with the wrappers at the exterior and the chosen copies at lookups. In particular the output at U is still the open identity. Use the actual resulting traversal. Leave the added administrative reductions delayed.

Here is the induction more explicitly. For a generated piece keep its original counterpart, the expanded type operands, and for each term assignment the whole indexed list of pieces at the corresponding old argument. The unentered pieces in these lists may be specified later **once**, even when a list has been captured by other closures. At an application allocate its k argument positions and pass to its one function position. A type application substitutes the expanded operand. A term β step stores the allocated list, in order, at the k binders. Such an application has only one consuming introduction in this run, because we are still on the one head route of a piece. At lookup take the chosen fresh position, retaining the entire original pending list in its expanded form. This starts a new piece with the environment of the old operand. At an exterior input inserted by the wrapper, the applied list instead reduces to the old neutral with the first argument from each block projected. These blocks have **no** internal introduction consuming them. For each selected argument the projection supplies k insertions of each fresh child input. Their heads are fresh neutrals when demanded, so none can restart a generated piece. Continue by the same induction in the selected child, with the other children still untouched. This establishes the invariant in order of first entry, including at the roots. It also shows why one need not make a single syntactic occurrence with two prescribed indices, or assume that arbitrary index selections would preserve a β step.

Each grouping, directed edge and containment step on the expanded public type projects to one on V. A child has the same free local names in each copy, and an entire strict descent follows one branch in one root. Disjoint copies of a binder are distinct, even when the types supplied are equal.

### Type provenance

Keep the written public spine intact when opening it. Each public quantifier creates a distinct choice, an assignment to its receiving variable. For a fresh exterior type X, follow the required type operand backwards to its introduction. A compound cannot become the bare X. At a private type substitution follow the variable supplied. At a public substitution also record that particular choice. In forward order this gives a list P_X of transfers, all in the introducing pass. Private transfers stay with one party, public ones change parties. The list has odd length from the introducing party to the other, with weights +1,−1,…,+1. Reversal preserves the weights on the respective transfers.

Here is a detailed ownership check. It is important even if both programs use the very same closed type. Use [long typing with marked constructors](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-projection.md#the-first-entry-of-a-fresh-type-into-this-call). Mark the public types by their positions, and the types at the two ends of U separately. Derive each long expression down from its marked goal at introductions and up from its head declaration at eliminations. Give constructors in a type operand private marks of its supplying side. At term arguments follow the computed domain. Only atoms need to be compared at the end, with the same lexical name. Hence these typings exist. Substitution respects the marks. On a public position of positive sign the introduction is on E and the elimination on D, exchanged in a domain. All uses of a private constructor are on its own side. The expansion into copies respects this derivation, with separate positions. The structural wrappers at the exterior expose the prescribed introductions and eliminations, forwarding domains with the roles exchanged. They act by identity at an atom, including with a pending tail. Internal administrative applications in a wrapper are local to its party.

For the **instances** of these types use the following argument from independent review.

* In the view of one party perform private type substitutions locally. Keep a fresh formal atom for each public type reception on this party. Use a different atom at every execution. Keep fresh exterior introductions too. Vertices are pairs (party, local type), up to bound renaming. In particular leave all these free names unchanged inside compound expressions.
* At a public universal open a new edge from the fresh receiving atom to the operand in the sending party's local view. The latter uses only earlier free names. This adds a fresh leaf to a vertex, possibly itself new. In particular **every component has just one vertex which is not a public reception atom**. To find it follow the edges towards older assignments, stopping already at a compound. Do not replace atoms **inside** a compound on this walk. This also applies to vertices never used as suppliers, with no incident edge.
* In the head calculation a written public subtree has two views obtained with the enclosing assignments on the respective parties. A universal extends these assignments by the edge above. An arrow reverses the pair at its domain. Store that pair at the reference for its argument. At a lookup restore the pair of that reference. At a written public terminal the views are the two ends of the edge for its binder. At a lexical join the two views are equal on one party. In particular when one list of eliminations up to an atomic result is put before an already waiting list, the intervening local goal and result agree with exactly the same local substitutions.

These rules prove by induction that a pending private elimination beyond a written prefix matches a private introduction at the **same local type on the same party**. In detail, while matching constructors on a public prefix use its two views. A variable lookup can switch to another public prefix, retaining the intervening comparison at the end of that prefix. When continuing beyond a terminal, concatenate the edge at that terminal and the local identities. A lookup of a private binding adds just a local identity by the earlier private match at which the reference was received. Thus the join at the end of any number of such forwards is a walk in the displayed forest. If the two ends expose constructors outside the public prefix, they are compound local views. They must be the very same vertex. For an arrow record the matching local domain and proceed at the common codomain. For a universal substitute the one local operand at both ends and proceed with the resulting equality. This restores the induction hypothesis before any further private match. Equivalently the matching invariant on a pending list consists of public prefixes with their paired domains, walks between the exposed ends, and local eliminations with their own domains. Introducing a binder consumes the corresponding first operation. Pushing a head list uses the lexical join above. A walked link is needed only at the boundary of two lists. Equality of erased types alone would be insufficient.

At a surviving neutral there is no private tail after the outside list because its result is a fresh atom. The type arguments are bare by the open identity. For a child of that head start a new pass with the two outside views at that child, inherited respectively from the introductions and the operands of the head. This keeps the exterior names paired throughout. Fresh X can be obtained on the other side only through the successive bare public edges back to its introduction. This gives precisely P_X. Private substitutions in this description are substitutions in the local types only. They need not be performed in the terms, and ordinary closed tags throughout can be read by following the stored assignments. The same checks work with the [marker wrappers](#transmitting-a-marker-for-a-later-binder) below. The extra free marker names occur in new argument positions only, and the calculation in question stops before their use. See also the [tree invariant](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-interfaces.md#why-the-private-contractions-are-safe) for private tails.

## Two conservation tests

For a consecutive segment of passes on a branch take as vertices the public type choices made during that segment. Each term argument supplied at a public opening gives a gate. Join the vertices occurring free together in the **written** domain of any such gate in the segment, using the actual ancestral assignments. Take connected components, including isolated choices. A type expression supplied for a variable adds no edge. For X introduced in the segment let n(C,X) sum the weights of P_X in C. The total is one.

1. **Common child.** If X and Y introduced in the segment occur free together in one term domain on its last exterior spine, then n(C,X)=n(C,Y) in every component. This is [ordinary segment conservation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-pass-parents.md#counting-from-the-two-ends). It holds also for an earlier witness within the segment, since extension can only join old components.
2. **Later binder.** Use the entire prefix through the introduction pass of X. Let D₀ be a child there mentioning X free, and Y any binder inside D₀. Keep the old choices, but for now use only the gates of the **frontier**. These are the unentered term arguments at already opened public spines, and any unentered public roots as separate initial supplies. Give each such gate its own vertex joined to all choices free in it. Every later transfer of Y is under exactly one of these gates. Include the root of that gate's type when locating the transfer. Then in each frontier component C,

        n(C,X) = sum of weights of Y transfers beneath its gates.      (2)

The transfers of Y in (2) are counted at their enclosing gate, without any requirement that X is free at the Y spine. The distinction between a child mentioning X and a child **inside it** mentioning X is critical.

We prove the tests below. First we show precisely why they suffice.

## Deriving the word comparison

Use the full prefix components with all past gates unless explicitly taking a segment or frontier. The following facts concern a forest of written copies. Each public node in it has at most one opening.

* A component has a shallowest activation, with its participating choices there in one group. Its group reaches every participating group by directed edges, allowing equality. Every gate using a choice of that component is in a child assigned to that shallowest group. An isolated vacuous choice has no incident gates.
* On extending the prefix, distinct old components cannot merge. Any new component still disjoint from old choices is under one old frontier gate, if one counts an unopened root as such a gate.

Here is a direct verification. Process activations in order. At one activation the new choices are grouped by precisely their own child gates. If a new group meets any old choices in those gates then all such old choices were already free together in the argument just entered. They already belong to one component and directly reach the new group. Their activations are strict ancestors. Even an additional gate containing only old choices from the segment makes no new link, for the same reason. Propagating down the assigned child gives the assertion about incident gates. Newly opened roots have no old choices. All new activation paths start under a unique formerly unentered domain or root, and only old choices could join different such domains. The same reasoning works within a segment, ignoring variables assigned before it. In particular these properties do not require any convention about zero net counts.

For a source chain choose a member Xᵢ of Gᵢ witnessing the child containing Gᵢ₊₁, and any member at the last group. Follow the source branch up to each Gᵢ in turn. At G₁ choose a full component with positive count for X₁. Suppose C is the current positive component at Gᵢ. At a nonfinal step use the next selected variable.

Mark the frontier gates using a choice of C. They see no choice of a different full component. Sum (2) for Xᵢ,Y=Xᵢ₊₁ over all frontier components with choices in C, including isolated choices. The Y weight below the marked gates is positive. At the pass introducing Y the choices under these gates are part of the extension of C or of new components confined there. Conversely every new choice joining C is under a marked gate. To join C the first such link must use an old choice free in that domain. Thus the counted Y transfers form a union of whole components' Y contributions. Choose one component with positive contribution. Its shallowest group has either stayed unchanged or moved strictly inside an assigned child of the old one. These are the Hᵢ of (1).

For the height assertion fix **one** selected full component at Gᵢ. Independently continue from this prefix on a longest directed path from Gᵢ. The extension of the selected component still has the same positive count for Xᵢ. Use the suffix from the introducing pass of Gᵢ through the last pass of this path. At least one suffix component inside the extended component has positive Xᵢ count, since all Xᵢ transfers occur in that pass. The first conservation test along the path gives equal counts there for every variable of every group on it. Indeed group links and directed edges each have a common-child witness in the suffix. In passing to the next suffix, starting at the next group's pass, components can split. Some contained component still has positive count for this next group, since its transfers are all retained. Continue to the end.

The shallowest groups of these suffix components are strictly descended and linked by directed paths. Each shallowest activation occurs in the first pass of its suffix, as it is above or at a transfer made in that pass. It cannot predate that pass in the suffix. Each next group is reached inside the preceding component and was opened strictly later. The original full root Hᵢ reaches the first such group, **strictly** if it already existed before this pass. This proves l(Hᵢ)≥l(Gᵢ) with strict inequality for a repeated root. The independent continuation is legitimate because the prefix precedes any choice of child at this head.

Projecting (1) back to V and taking the maximum gives w(U)≤w(V). For an empty source graph this is automatic. The only remaining ingredients are the two conservation tests.

## A small semantics for the two tests

Here is a version of the [predicate comparison](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-dependence.md#building-tests-at-a-prescribed-type) needing only the ordinary untyped λ calculus. Work with closed untyped terms with inert constants, modulo βη. Call this set R. Use ⊥=h h with h=λu.λz.u u. It absorbs every argument. A record is an inert header constant applied to its fields. Such records are injective in all fields, disjoint at different headers and distinct from ⊥, by untyped βη confluence. Distinct header constants are available for every template below. No evaluator comparing two terms for equality is needed.

Use closed System F types as tags. Represent them in R by Scott codes of finite syntax trees with de Bruijn indices for bound variables. For instance use three selectors taking v,a,q to v i, a s t, q s respectively, with a standard numeral for i. For an open type **operand**, use indices for binders internal to that operand only. Free variables, including those of surrounding term-level type abstractions, translate as bare term variables. Thus substituting a type for such a variable gives exactly substitution of its code, since the internal indices of a separately inserted type do not change. Translate the term constructors by untyped λ and application for both sorts, using those codes at type applications and dropping term annotations. This validates both β and both η rules on arbitrary values. In particular ΛX.t[X] translates to λx.t′ x.

A predicate is any subset of R containing ⊥. Give each closed type a nonempty menu of such predicates. A type variable is interpreted by its assigned predicate. An arrow requires passage on every passing input. A universal requires passage at the code of every closed tag with **each** predicate in its menu. These interpretations all contain ⊥. Use all predicates at every tag except one fresh selector L=∀A.A→…→A with a singleton menu. Choose L after the finite terms and calculation, wider than every written type operand and distinct from every actual type argument used in the traversal when the free type variables are set to O. Any defaults used for finite declarations can be included before choosing L.

Ordinary typing is sound for these derivations. Use the type-substitution induction on interpretations. A variable operand uses its assigned predicate. A compound operand cannot become L by closed filling unless it already was L. Every proper subtree of L has a free occurrence of the surrounding variable, and a closed filling cannot have one. Thus the predicate of every compound operand is allowed. At type abstraction vary the predicate and tag, using freshness in the context. The other cases follow by the definitions. This is the same width restriction as in [the earlier semantics](carrier-amplification.md). The restriction on written operands is needed for typing, never for raw βη equality.

### An equality test at an arbitrary domain

For a finite type D₀ with distinct free variables X,B there are fixed predicates for its other free names, two sequences of predicates Xᵣ and Bₛ, one menu at L and **one** value x such that

    x passes at D₀    iff    r=s                                     (3)

for all natural numbers r,s. Give the free variables tag O. The two names need only occur, in any signs. The tables defining any one predicate can use only its own index. This point is needed when a result variable occurs elsewhere too.

Use a distinct template at each requested test. It abstracts all slots of the result spine in order, guarding each type slot for the code of L, producing ⊥ if any guard fails. A fixed finite tree pattern checks this tag on all codes. On success it returns a record of its parameters and all term inputs. The records at a given result variable are judged by its own predicate table. All bound variables at active guards use the same table at L. Include ⊥ in every table. In unspecified regions one can accept all remaining values. Template values are distinct from ⊥ and injective in the parameters, by applying at L and bottom term inputs. The templates are fixed before any table is defined.

Choose one occurrence each of X and B and encode a row r by the bits [r=i] for i natural. First make a template testing any conjunction or disjunction of demands on the chosen bits, including complemented demands, at a supplied i and orientation. The parameters are inert coded data. At a spine the terminal can check its own demand, if any. At each child containing demands use a template for the dual connective on the complemented demands. Its passage means failure of the corresponding child condition. For conjunction, reject the record if the terminal demand fails or **some** relevant argument equals its designated child template. For disjunction, reject if no terminal demand holds and **all** relevant arguments equal their designated templates. Empty conjunction and disjunction have the usual meanings. The arrow interpretation itself checks that an argument used to witness failure passes. Other positions can be filled by ⊥. Thus these rules implement the asserted tests by structural induction. They use equality in the definition of a subset of R only. They do not require a decision operation in R.

At D₀ itself let the table reject a record for exactly the following possible disagreements. For some i and orientation, one chosen bit is 1 and the other is 0. In each immediate child with chosen occurrences require the exact template testing its share of this conjunction, with these parameters. Use ⊥ elsewhere. If the result is a chosen occurrence check its demand at this table. At least one child is used since there is only one terminal. Template injectivity keeps the parameters consistent. This witnesses a failure exactly for unequal rows. The resulting template with no variable parameters gives x in (3). The table rules are simultaneous and compatible by disjoint headers, even for results at unrelated free variables. Capture-avoiding renaming of one endpoint variable does not change the test.

## Transmitting a marker for a later binder

For test 1 use the two free occurrences in the given child directly. For (2) a variable bound inside D₀ is unavailable as a free variable there. We insert an argument at that binder and follow it separately through each transfer, as in [the column construction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-attachments.md#sending-the-arguments).

Write the actual P_Y as j=1,…,m, in order from introduction. Use distinct free type names B₀,…,Bₘ₊₁ and term variables uⱼ:Bⱼ₋₁→Bⱼ for 1≤j≤m+1. Give uⱼ only to the party **supplying** transfer j, and the last map only to the party supplying Y at the required head. These owners alternate. On the shared public types put a term argument at Bⱼ immediately after slot j of this transfer list. Each is a different position by unrolling. On the exterior side introducing Y put one argument of type B₀ after Y. At the opposite copy put Bₘ₊₁ there instead. No further changes at these boundaries. These are separate typings of the two programs.

For implementation, inside each program add arguments at B₀,…,Bₘ after **every** universal. Translate its abstractions and applications accordingly. At a bare operand pass on the entire received list for that variable. At a compound supply defaults. This is typed by direct induction since the added types are fixed and substitution commutes with the type change. Use a default of the internally translated type for any old default parameter. Adapt the boundary lists by structural wrappers. Keep type operands unchanged in the wrappers, transport the old term domains in reverse at arrows and use identity at a variable. At each binder supply the following extra arguments, with unneeded entries received internally set to defaults.

* At a public supply j send uⱼ applied to entry j−1 of the internal list. The recipient retains the supplied term at entry j.
* On introduction at Y retain the new term at zero. At the exterior head returning Y use uₘ₊₁ applied to the internal entry m.

On identifying all B's and taking identity maps the open identity is preserved. The unchanged computation up to each old head has the old delayed steps with the inserted lists and wrappers. A supplied old term is wrapped for its domain. At a variable the wrapper does nothing, even on a compound instance with further pending eliminations. No new entry can be inspected to select an old head. In the traversal each private β step has its old substitution with additional entries. Each public prefix passes the old arguments through these wrappers exactly once per original entry. An exterior head has all required old arguments. At the required bare Y operand the successive transfers pass the fresh new term along positions 0,…,m in turn, private substitutions preserving the entries, so its new argument is exactly the new variable up to identities. This proves the identity including that argument. The same reasoning works with the u's interpreted as raw identities. On the prefix ending at the pass introducing X none of these new public argument slots has yet been opened. They all lie inside unentered gates. In particular the original old public bindings entered by this cut still have at most one entry across the old heads of the whole traversal. Reading the extra exterior argument only uses the list entries along P_Y and identities, never such an old term binding.

### Which bindings are on the boundary

The public entry in the adapted calculation is the binding **between the two adapters** at the shared decorated type. For instance if an argument goes from D to E, its domain adapter on D builds a closure at the shared type. The E adapter binds this closure, and presents its local conversion of that variable to the inside program. Only the first binding on E, with the shared domain, is the public binding for this argument. The program's own parameter is now local. The same applies in reverse, and to the separate public inputs of the decoder. A mask on the shared binding affects values of any local aliases through their saved environments.

To see the stack invariant after adaptation, compare one expanded traversal step with its implementation between the adapters. At a written ∀ the two adapters pass the type argument unchanged and route the added list entries. The new local type assignment is the shared formal atom on the receiving side, or the actual local operand on the supplier side. At an arrow each adapter binds one term and forms a closure with the domain adapter in the reverse direction. The shared domain pair and its assignments are stored at that crossing. No domain closure is entered yet. At a variable leave the remaining operations pending. The shared terminal relates the two views by its binder edge, while the wrapper makes only local identities. A jump to an argument restores this pair and executes just these rules on its domain. Interior private lists carry the new internal entries as ordinary additional local operations. At a join past the terminal the same walk proof as before gives equality of the two exposed compound local views, so these additional private operations match there as well. The new public arguments have atomic types Bⱼ. They occur only at the indicated later positions and create no boundary walk in the prefix. Thus up to administrative steps each preexisting public entry still corresponds to one crossing of its shared binding. In particular the separation used below survives the adapters.

## The game at a cut

Use the segment for test 1 and the prefix for test 2. The incoming party at the last pass tries to establish passage of x at D₀. Give all exterior term inputs other than this one value ⊥. Set all exterior type tags to O with the predicates of (3), assigning unused names any fixed predicate. The role of B in (3) is the second variable of test 1 or the marker in test 2. In test 2 give all marker names tag O, the u's raw identity values, and assign their predicates as specified below. Codes and raw term inputs stay fixed through all comparisons.

Every actual public type opening in the game gives its supplier a move choosing a predicate for the variable received there. The range is unrestricted at its tag. Only the transfers of the compared variables are pinned at individually specified predicates. For test 2 pin X and take the predicates of B₁,…,Bₘ as the other list of pins. The latter are parameters throughout the game. All other exterior bare paths in the segment can be pinned to their respective fixed predicates. Before a segment of test 1 use ordinary canonical assignments on both sides. No varied exterior name has yet been introduced there.

Use the following public term tests in chronological order, interleaved with the type choices. Inputs at independent public roots are supplies by E before the ordinary traversal. At each tested term gate check the raw value supplied at its **written domain**, with predicates at the free public names taken from the corresponding enclosing choices. The first failed test loses for the supplier. With no failure the establishing party wins. A surviving exterior neutral is never tested or evaluated. Proceed to its indicated argument and introduce the next exterior list. Stop just before descending to D₀.

### Which term values are used

For test 1 keep the ordinary term tests of the segment. The initial root supplies already pass by typing if they precede this segment. For test 2 use the following **different valuation**, including on the initial root supplies.

1. Fix the entire syntactic head calculation through the cut. Mark every public term binding whose assigned closure is entered by the cut, roots included. Mark no other binding.
2. At a marked binding use ⊥ as the value of the variable in the receiving environment. Omit its gate test. Keep its actual supplied expression and its saved environment for the syntactic jump on lookup.
3. Evaluate every other argument in the valuation so obtained, recursively honoring all earlier replacements. Check each unmarked public term supply, and at the receiver assign its checked raw value. Private β bindings use ordinary evaluation in their own supplying environments with these same replacements in effect.

The test list now consists exactly of the frontier gates. No change to the code at an earlier type assignment is made. The lookup schedule was fixed before giving any values. In particular a jump through a marked binding is **not** evaluation of ⊥ as a function. There is no assertion that other arguments have their old values.

**At the cut** the value supplied for D₀ equals x. For test 1 this is the original open conversion. For test 2 identify all marker names and set the maps to identity. Take the unevaluated residual argument with its delayed environment. Unfold its assignments in reverse order of creation. Stop at each marked binding execution, substituting a fresh variable of its actual type after merging, interpreted as ⊥. One may use the same fresh variable wherever that very assignment occurs. This is a typed term after the identification, by ordinary substitution, with values exactly as in the modified valuation. In particular a closure extracted by an earlier computation has the environment saved for that closure. The calculation which reached it is not repeated in forming this term.

Follow the remaining η expansion of the residual argument. It has all the old head steps since **no** lookup in it can use a marked edge. Such a lookup would enter its public term binding twice in the unrolled traversal. This follows by induction up to each next lookup or surviving head, including any private eliminations waiting beyond a public prefix. At a surviving neutral continue in each child with the saved assignments, making the same substitutions there. Type operands are unchanged by the term replacements. For the extra exterior argument the list calculation above also avoids every marked edge. Hence the residual term is convertible to the supplied fresh variable even with those new defaults. By raw βη equality it has value x. With separate marker names of equal code and the same raw identities, every raw value in this modified calculation is unchanged. The equality therefore holds for the game, without assuming that the two separately typed programs compose at differing exterior types.

### Canonical play on one side

Read the two lists of pins **from the end belonging to the establishing party**. For the marker list this means from the introducing end if that is the establishing party and in reverse otherwise. All lengths are odd. In a forward test require entries 2 and 3, 4 and 5, etc., to agree in each list. Use the first entries at the establishing exterior endpoints. In a backward test require entries 1 and 2, 3 and 4, etc., to agree, using the last entries at the opposite exterior endpoints. In the marker test take the relevant outside B₀ or Bₘ₊₁ predicate equal to its adjacent pin. Thus every u available to the party being verified passes on its identity value. No assumption on the opponent's maps is needed.

For a forward test with x passing at the establishing endpoints, the establishing party can win. For a backward test with x failing at the opposite endpoints, it cannot win. Here is the verification.

Play canonically on the establishing side in the first case and on the opposite side in the second. On that side give each public type supply the predicate of its written operand in its own current environment. Give each reception the predicate chosen by the other party. The required pins on supplies agree with this rule. A bare operand along the path either starts at introduction or comes from the preceding reception, private variable substitutions preserving its predicate. The pairing just imposed gives precisely these equalities for the verified side. At a receiving endpoint the last received predicate is that side's endpoint value.

We spell out the local typing induction. Use the local views at [type provenance](#type-provenance). Interpret each atom for a public reception by its particular predicate choice. Keep each exterior name's predicate on this side. Private substitutions, performed within that view, preserve interpretation by type substitution. At public openings the verified party's domain interpretation agrees with the public test. For a type supplied by that party this is type substitution with the canonical choice. For a type received it is the interpretation of the variable itself. This holds also down domains with inherited choices. At a private arrow binding of this party the two local views are literally equal, including the names of any received atoms in their domains. Thus ordinary typing of the supplied argument there gives a passing assignment. This reasoning uses no inference that a value passing an opponent's arbitrary predicate on a public variable passes at the compound pointed to by that variable. If the traversal resumes inside that compound, it resumes with its own closures and assignments. Earlier neutral arguments are entered in the lexical environments of their suppliers. Earlier exterior variables with value bottom always pass.

Induct now through bindings. Whenever the opponent has not yet failed, every public reception on this side has a passing value by its gate, or by the use of ⊥. The private bindings pass as above. All lookup jumps use the saved syntax with its own earlier assignments. They need no equality between a variable's current raw value and the value of its saved code. Consequently every tested supply by the verified party passes by typing. The induction uses passing initial term inputs only for that party. In the forward test this includes x. In the backward test x enters only the other party. Against a winning strategy no test would then fail. At the required neutral the verified outgoing party must therefore supply a passing argument for D₀. Its predicates on exterior names are precisely its own endpoint predicates. Its raw value is x by the cut calculation, contradicting failure there. This proves both implications.

### Why the weights must agree

Write the winning formula backwards from truth. The establishing party's tests give conjunctions, the opponent's tests give disjunctions with their negations. Unpinned choices give existential or universal quantifiers respectively. Every test value apart from predicates is fixed. Its predicate parameters are only those free in the written domain, with the actual bindings. In test 1 earlier choices have fixed predicates. In test 2 the marker parameters present in a gate are exactly those at the Y transfers under that frontier gate. An earlier type operand can involve arbitrarily many marker names. Its public choice is a quantified predicate over a fixed range, so this fact creates no additional free parameters of a test.

Eliminate unpinned quantifiers from the inside. This leaves a finite Boolean combination of factors, each seeing pins of just one component. Indeed put a finite combination in disjunctive normal form for an existential and pull out factors independent of the choice. Combine the others under that quantifier. Dually use conjunctive normal form for a universal. All the combined factors were in the same component. A factor can still have internal quantification. No finiteness of the predicate range is required.

Fix a component C. Walk along each list in the indicated order starting at height zero. At an odd position belonging to C go up one and at an even one go down one. At all other positions stay level. Count a marker position at its unique frontier gate. Use the lower of the two heights at each step for the forward pin and the higher for the backward pin. An increasing relabeling of the finite set of heights by naturals gives indices for (3). The pairing conditions hold, including at positions where there is no change. Both starting indices agree. The two final heights are exactly the two sums to be compared. If unequal, (3) and canonical play give different game outcomes.

The outcomes must agree for some relabeling. This short argument replaces the use of infinite Ramsey in adf3af0. Take a and b to be the minimum and maximum of all heights on both walks, including zero. If a=b both sums vanish. Otherwise put k=b−a. Every varying pin of C has forward height in a,…,b−1 and backward height exactly one higher. Its factors see no varying pin outside C. Color each increasing k-tuple of naturals by the list of truth values of these factors, substituting the tuple for a,…,b−1 in the forward pins. These lists have fixed finite length.

**Sliding one place.** For every finite coloring of increasing k-tuples, k≥1, some increasing (k+1)-tuple has its first and last k entries of the same color. For k=1 use pigeonhole. Given a coloring of (k+1)-tuples, color each k-tuple by the **set** of colors of its increasing extensions by one entry on the right. Take two consecutive k-windows with the same set by induction. Their combined (k+1)-tuple has a color in the first set, so extend the second window by a fresh larger point realizing it. These are the two required consecutive (k+1)-windows.

Use the resulting (k+1)-tuple to relabel a,…,b. The first window gives all forward pins of C and the last gives all backward pins of C, using the same positions within each window. Their factors agree. Every other factor has the same arguments in both games. This contradicts the differing outcomes and proves both conservation tests.

## Stress tests and review

### Why masking before separating entries would be wrong

An independent reviewer proposed this test. Use

    K(A) = ∀Y.Y→A             M(A) = ∀T.(T→T→A)→T→A
    U = ∀X.K(X)→X             V = ∀A.M(A)→K(A)→A
    W(A) = Z(K(A))

    E p [A] m a =
      m[W(A)]
        (λf g. f[A] (λ_:K(A). p[A] (ΛY.λy. g[A] (λr:K(A). r[Y] y))))
        (ΛR.λv. v a)
    D h [X] x = h[X] (ΛT.λk t. k t t) x

The result is p[X] (ΛY.λy.x[Y] y). There is a private type application waiting at the first lookup of t. At the head p the later occurrence through g still needs t. Giving this shared t a default in the residual loses x. Instead put two T inputs in M, supply the same box twice and use k t₁ t₂. Marking the first binding now preserves the answer. X occurs in K(X) only at the result. This tests the detached child in (2).

### A cancelling pair on an unentered root

An earlier claim in [the attachment note](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-attachments.md#two-consequences-and-a-limitation) fails. With one written h, set

    U = Z(Z(O))          I = ∀R.R→R       i = ΛR.λx:R.x
    K(A) = ∀C.(C→A)→(A→C)→U→C
    V = ∀A.K(A)→I→A

    E p [A] k _ = k[A] id_A id_A p
    D h = h[U] (ΛC.λs t q.t (change q)) i
    change q [X] k = q[X] (λz:Z(O).k (child z))
    child z [Y] f = h[Y] (ΛD.λs t q.z[D] (λo:O.t(f o))) unused
    unused = h[I] (ΛC.λs t q.t i) i

The first root reduces D(E p) to change p. At the second root the result of child z is ΛY.λf.z[Y] (λo.f o), hence z. The ignored I argument makes a reference to the first root survive syntactically in the residual without a second entry into that root. This is an open split. Number domains from zero. The transfers of Y have the following positions after giving the two actual calls distinct inputs.

| sign | root | spine |
|---|---|---|
| + | second | () |
| − | second | (0) |
| + | first | (0,2,0,0) |

At exposure of p the second root has not been entered. Its leading column lies on the root itself and in **no** term domain. Omitting the unentered root supply would leave weight +1 there with no X at all. Including it gives zero on that root and one via the first, as required by (2). In fact the Y total at each unentered root must be zero since such an initial supply has no old choices. It need not have zero transfers. The full component argument above uses positivity of a sum at the selected component only.

With distinct markers B₀,…,B₄, D has just u₁,u₃ and E just u₂,u₄. The extra argument at the returned z is u₄(u₃(u₂(u₁ x))). Both the composite and the merged identity are tested. The unentered encoder is tested at its whole decorated public type. Its later use can depend on two columns at once even if no arrow domain on the public type contains both.

### Two private tails with a received type

A separate referee gave the following test, using I and i as above and K(A)=∀R.R→A.

    M = ∀T.I→T→T             N(A) = ∀T.K(A)→T→A
    U = ∀X.K(X)→X            V = ∀A.M→K(A)→N(A)→A
    δ[T] k t = (k[I] k)[T] (k[T] t)
    n_X[R] w r = w[R] r
    D h [X] x = h[X] δ x n_X
    E p [A] m a g =
      (m[K(A)] i
        (ΛR.λr:R.p[A] (ΛY.λy:Y.g[Y] (m[K(A)] i a) y)))
      [A] (b[A])

The result is p[X] (ΛY.λy.x[Y] y). On E the long expansion of the argument to g[Y] has private eliminations [S] s waiting on K(A), with the **received** A. On D the private [T] after k[I] k is at I. Each matches a local introduction on its own side. The Y path is through g, w, a. The compound operand K(A) needs no marker. The later bare [S] does. Directly masking m at p loses the answer again. For a small explicit separation give m three inputs at I, supply i three times, use a different one at each occurrence of k, and supply two such methods for the two uses of m. The two sides now type-check with the alternating maps of this path, and changing the last map to a constant loses the extra argument.

### Finite checks

On 27058b7 plus this note and `experiments/global-projection/column_cuts.py`, Python 3.13.13, run `python3 -B experiments/global-projection/column_cuts.py` (SHA-256 `a9c58263fc9431115b47af43f9cd598de01c07a0b744b9ed18af827e324e9211`). There are no random inputs or dependencies beyond the repository and standard library.

* All 10,180 closed types through ten nodes satisfy the stated effect of Z. With vacuous variables kept, the words (1), (1,1), (1,1,1), (2) have counts 5,139, 4,893, 82, 66.
* 13 open checks passed, using 2,033 cached contractions against 20,000. A separate delayed traversal with limit 50,000 steps per identity checks ownership, bare transfer paths and signs, private bindings and both incidence laws. It calculates separate public entries by actual visits with additional unused copies, keeping the older links on these copies. It does not generate all the expanded terms. It checked 13 common-child comparisons and 72 later-binder comparisons. The three-transfer example and two linked three-transfer paths include both signs.
* The residual test substitutes fresh variables for already entered bindings directly on the supplied terms before general unrolling. It demands successful open recovery whenever none of these bindings is needed again. With repeated lookups it deliberately tries the unsound replacement as a negative control. The example above fails once with a shared entry and passes at every cut with the two entries.
* For [C028](../research/claims/C028.md) at Z with seed O the target word is (2) and every tested source, up to nine ones, is smaller. For Joint and Binary both sides of each genuine open retraction give (3). Both open iteration equations still pass. No claim about the full law follows from either of these controls.

`python3 scripts/check.py --experiments` passed, including 35 tests and E001–E004. The full formal gate was not run.

### Explicit copies and typed marker tests

On c488ba7 plus the correction and validation changes, Python 3.13.13, the following commands have fixed inputs and the same contraction and traversal limits as above.

* `python3 -B experiments/global-projection/column_cuts.py` (SHA-256 `091e50241b31cffad10a03ca9259c1517ab100ae1e2ee671a46a6995bb739cac`) retains the original checks and adds both specialized steps at a free S and the open Z(S) ≤ H(S) split. The total is 16 checks with 2,061 cached contractions. The same 10,180 types also pass the H lower bound and the P equality. A mode for explicitly separated entries drops consumed gates in the frontier calculation instead of retaining links via spare copies.
* `python3 -Bu experiments/global-projection/column_entries.py` (SHA-256 `844992b3a86284775327279164187555ce36ff7cc6782086c768329f223da49c`) passed 16 checks with 3,928 cached contractions. The two marker tests above use the existing adapter with one extra unused internal position. At the two-root split the merged traversal uses 16 distinct public entries. All five residuals return the required variables, two with actual replacements. For the private-tail test the negative controls are loss on masking the shared binding and a different open form on dropping the last map.
* The unroller selects the maximum number of entries actually needed for any one binding in the given examples. It explicitly generates both typed terms with their exterior maps. Unused copies use index zero throughout or, at arity three, a short typed default at that subtree. No such default is entered. The full traversal checks the same external addresses and bare paths as before, distinct public entries, the two incidence tests, and conversion of every residual after masking. Across nine cases there are 64 residuals with no loss, 13 common-child and 34 frontier comparisons. This includes the two-root and repeated-t examples, one through three Z layers and both readers. An earlier attempt to generate even the unused copies in full at three layers was interrupted during normalization and is **unknown**. The successful arity-three checks use defaults.
* In the original shared Joint and Binary each of five attempts to mask a binding used again loses the residual. After separation the respective 31 and 37 public entries are distinct. All 16 and 22 residuals pass. These are still the actual open retractions, with iteration tested independently on the original terms.

### What Lean checked

The isolated lemmas below used Lean v4.33.1 with one thread, via `lake env lean --stdin` in formal/. The dependency lists for the forest and the word order contained only propext and Quot.sound.

**Does the existing H specialization require any extra condition on the carrier?** No. Using the same command on the existing built import I checked the following after correcting a namespace error on P.

```lean
import FrontierResearch.CarrierAmplification.Full
open F17 F17.FiniteSpecialisation.Relative F17.CarrierAmplification.Full
#print T
#print RAlg
#print F17.P
#print F17.LeftInv
#print F17.Conv
#print F17.Algebra.foldAt
#print F17.Algebra.under
#print Embeds
#print F17.Interaction.recursion
#print F17.Algebra.Law
#print F17.CarrierAmplification.Full.split
#print axioms F17.CarrierAmplification.Full.split
```

The [existing split](../formal/FrontierResearch/CarrierAmplification/Full.lean) has hypotheses that n is a closed type, c and r are closed terms of the displayed constructor and full recursor types for H, and the open law holds. Its conclusion is Embeds 0 (T n) n c (decode n r). Here T is H, and LeftInv uses variable 0 with both β and both η rules in Conv. The printed dependencies were propext, Classical.choice and Quot.sound. This readback did not rebuild the library. The argument above needs only typed endpoints and soundness of conversion under raw encoding. It requires no converse from raw equations in general.

**Can a walk through fresh reception names identify two different private views?** No. In `Roots17.privateJoin` a base value includes the party and the entire local expression, with the earlier formal names left in it. Number the receptions by time. Extend a finite example beyond its last reception by arbitrary base targets. A first local-recursion version failed to make the decreasing proof and equation names available. This version proves the forest assertion. It assumes the links have the specified chronological form. It does not extract them from a System F reduction.

<details>
<summary>Forest input</summary>

```lean
import Init
namespace Roots17

-- The receiving atoms are numbered in creation order.
-- A base encodes a party and the full local syntax, including old names.
inductive View (Base : Type) where
  | base : Base → View Base
  | recv : Nat → View Base
open View
variable {Base : Type}

def Earlier (n : Nat) : View Base → Prop
  | .base _ => True
  | .recv k => k < n

inductive Walk (s : Nat → View Base) : View Base → View Base → Prop where
  | nil (v) : Walk s v v
  | link (n) : Walk s (.recv n) (s n)
  | sym {u v} : Walk s u v → Walk s v u
  | join {u v w} : Walk s u v → Walk s v w → Walk s u w

variable (s : Nat → View Base) (hs : ∀ n, Earlier n (s n))
def erase (h : ∀ n, Earlier n (s n)) (v : View Base) : Base :=
  match v with
  | .base b => b
  | .recv n => erase h (s n)
termination_by match v with | .base _ => 0 | .recv n => n+1
decreasing_by
  have lt := h n
  cases e : s n with
  | base b => simp
  | recv k => rw [e] at lt; exact Nat.succ_lt_succ lt

include hs in
theorem privateJoin (x y : Base) (path : Walk s (.base x) (.base y)) : x = y := by
  have keep (a b) (w : Walk s a b) : erase s hs a = erase s hs b := by
    induction w with
    | nil => rfl
    | link n => rw [erase]
    | sym _ ih => exact ih.symm
    | join _ _ ih jh => exact ih.trans jh
  simpa only [erase] using keep _ _ path
#print axioms privateJoin
end Roots17
```
</details>

**Does (1) suffice after collapsing repeated groups?** Yes. In `Cut17.noSelf` read the list from the deepest source group first. A true flag means this target repeats for the next shallower source, so the current comparison is strict. The function retains the current representative and drops the following one. For actual lists the flagged positions indeed have equal target heights, though the order argument needs only the strict comparison at the current position. Take the source chain to be the maximizing chain with the extra Z group at its front and the bound to follow from the definition of w. The test assumes the numerical weak and strict comparisons. It does not check their derivation.

<details>
<summary>Order input</summary>

```lean
import Init
namespace Cut17

inductive Le : List Nat → List Nat → Prop where
  | nil {ys} : Le [] ys
  | skip {m n : Nat} {xs ys} : m < n → Le (m::xs) (n::ys)
  | next {n : Nat} {xs ys} : Le xs ys → Le (n::xs) (n::ys)

-- One entry for each source group, beginning at the deepest group.
-- The flag says the same target group occurs again one step shallower.
structure Step where
  a : Nat
  b : Nat
  again : Bool
  weak : a ≤ b
  strict : again = true → a < b

def compress : List Step → List Nat
  | [] => []
  | x::xs => x.b :: if x.again then (compress xs).tail else compress xs

theorem dominates (xs : List Step) : Le (xs.map Step.a) (compress xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [compress,List.map_cons]
    rcases Nat.lt_or_eq_of_le x.weak with lt|eq
    · exact .skip lt
    · have h : x.again = false := by
        cases e : x.again
        · rfl
        · exact False.elim ((Nat.ne_of_lt (x.strict e)) eq)
      simp only [h, Bool.false_eq_true, if_false,eq]
      exact .next ih

theorem obstruction (w v : List Nat) (bound : Le v w)
    (dominates : Le (w ++ [1]) v) : False := by
  induction w generalizing v with
  | nil =>
    cases bound
    cases dominates
  | cons n w ih =>
    rw [List.cons_append] at dominates
    cases bound with
    | nil => cases dominates
    | skip h =>
      cases dominates with
      | skip k => omega
      | next => omega
    | next b =>
      cases dominates with
      | skip k => omega
      | next d => exact ih _ b d

theorem noSelf (xs : List Step) (w : List Nat) (s : xs.map Step.a = w ++ [1])
    (t : Le (compress xs) w) : False :=
  obstruction w _ t (s ▸ dominates xs)

#print axioms noSelf
end Cut17
```
</details>

**Can we shift the tuple by one position without changing its color?** Yes. The additional check after adf3af0 proves this for any finite range given by a covering list. The tuple length is n+1 for arbitrary n. One can give the coloring a default color off the increasing tuples of that length. The printed dependencies were propext, Classical.choice and Quot.sound. A first attempt failed on simplification of the length calculation. The version below uses the append lemma before simplifying. An independent read checked the application to pin lists.

<details>
<summary>Coloring input</summary>

```lean
import Init
namespace Shift17
variable {α : Type}

def subsets : List α → List (α → Prop)
  | [] => [fun _ => False]
  | a::xs => subsets xs ++ (subsets xs).map (fun p b => b = a ∨ p b)

theorem covered (xs : List α) (p : α → Prop) (h : ∀ b, p b → b ∈ xs) :
    p ∈ subsets xs := by
  induction xs generalizing p with
  | nil =>
    simp [subsets]
    funext x
    exact propext ⟨fun hx => by simpa using h x hx, False.elim⟩
  | cons a xs ih =>
    rw [subsets, List.mem_append]
    by_cases ha : p a
    · right
      apply List.mem_map.mpr
      refine ⟨fun b => b ≠ a ∧ p b, ih _ ?_, ?_⟩
      · intro b hb
        exact (List.mem_cons.mp (h b hb.2)).resolve_left hb.1
      · funext b
        by_cases hb : b = a
        · subst b; simp [ha]
        · simp [hb]
    · exact .inl (ih p fun b hb =>
        (List.mem_cons.mp (h b hb)).resolve_left fun e => ha (e ▸ hb))

theorem two (c : Nat → α) (xs : List α) (h : ∀ i, c i ∈ xs) :
    ∃ i j, i < j ∧ c i = c j := by
  induction xs generalizing c with
  | nil => exact False.elim (by simpa using h 0)
  | cons a xs ih =>
    by_cases found : ∃ i, c i = a
    · obtain ⟨i,hi⟩ := found
      by_cases again : ∃ j, i < j ∧ c j = a
      · obtain ⟨j,lt,hj⟩ := again
        exact ⟨i,j,lt,hi.trans hj.symm⟩
      · have rest (k) : c (i+1+k) ∈ xs :=
          (List.mem_cons.mp (h _)).resolve_left fun e => again ⟨_, by omega, e⟩
        obtain ⟨k,l,lt,eq⟩ := ih (fun k => c (i+1+k)) rest
        exact ⟨i+1+k,i+1+l,by omega,eq⟩
    · exact ih c fun k => (List.mem_cons.mp (h k)).resolve_left fun e => found ⟨k,e⟩

def up (xs : List Nat) := xs.Pairwise (· < ·)

theorem shift (n : Nat) (c : List Nat → α) (xs : List α) (h : ∀ l, c l ∈ xs) :
    ∃ l y, l.length = n + 1 ∧ up (l ++ [y]) ∧ c l = c (l.tail ++ [y]) := by
  induction n generalizing α with
  | zero =>
    obtain ⟨i,j,lt,eq⟩ := two (fun i => c [i]) xs fun _ => h _
    exact ⟨[i],j,rfl,by simp [up,lt],eq⟩
  | succ n ih =>
    let d (l : List Nat) (a : α) := ∃ z, up (l ++ [z]) ∧ c (l ++ [z]) = a
    have cover (l) : d l ∈ subsets xs := by
      apply covered
      rintro b ⟨z,_,rfl⟩
      exact h _
    obtain ⟨l,y,len,h1,eq⟩ := ih d (subsets xs) cover
    have mem : d (l.tail ++ [y]) (c (l ++ [y])) := eq ▸ (show d l _ from ⟨y,h1,rfl⟩)
    obtain ⟨z,h2,eq2⟩ := mem
    cases l with
    | nil => simp at len
    | cons a l =>
      refine ⟨(a::l) ++ [y], z, by rw [List.length_append, len]; rfl, ?_, eq2.symm⟩
      simp only [up, List.cons_append, List.tail_cons, List.pairwise_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact h1.1 x hx
      · have yz := (List.pairwise_append.mp h2).2.2 y (by simp) x hx
        exact Nat.lt_trans (h1.1 y (by simp)) yz

#print axioms shift
end Shift17
```
</details>

### Status

Independent readbacks checked the use of a separate value and jump target at a consumed binding, the role of unentered roots, the raw term model, and the deduction of (1) including later contributions of either sign. A separate adversarial reading of the whole proof supplied the explicit local-view argument and the repeated-binding test. The use of untyped confluence and System F normalization is as in [the source check](../sources/child-transform.md). The [original question](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about the whole language. One positive body suffices.

A further adversarial read at c488ba7 traced the impredicative example above, checked the word comparison and the residual typing, and requested more detail on the unrolling and on which binding is public. Both are now explicit. The separate review of the two-root counterexample confirmed the repair of the older statement. The main point for any further audit is the interaction of local typings beyond a public terminal with the modified valuation. The generality of the argument comes from the two conservation proofs. The revision including these clarifications, the new tests and the H consequence also received a read-only mathematical and code review. The review found no outstanding gap. The next verification question is whether the matching and masking inductions can be certified together for arbitrary typed open reductions. No new formal library, paper or general kernel theorem accompanies this note.
