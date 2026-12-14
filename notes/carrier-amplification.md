# What a full rule must detect at two fresh types

14 December 2026 · 17-ARBITRARY · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7693116757) · Base b8739ebe0adbfd378c63726c5ce5ef104b20ec79

[C100](../research/claims/C100.md) proves a necessary condition on arbitrary finite carriers for one positive body. [Start with the checked argument](#checked-reduction-and-membership-test). The two routes below record the initial proposals.

## Route

Consider the following single positive body H from [C059](../research/claims/C059.md). In this note T denotes the unknown representation. The earlier note names H(U) by T(U).

    P(X)   = ∀Z.Z→X
    S(U,A) = ∀X.(X→U)→(X→A)→P(X)→A
    H(U)   = ∀A.S(U,A)→A

Try to exclude a solution for H by deriving a split H(T) ≤ T on a free variable. Use C059 to deduce full P at T. For each n, transport the split to an enlarged representation mutually retracting with T, using n reader arguments. Protect the whole new spine from substitution by moving the final result binder to the front. Audit every type argument in the **unreduced** programs. Apply C031 and C032 to full P at the enlarged type. Check whether the same method lets one combine several signs at a single off-spine binder. Test on the carriers in C062 and C097. The purpose is to impose conditions on the original T regardless of proper closed subtrees. The initial sign tests by themselves would leave mixed binders open.

The [source problem](../research/problem.md) permits positive occurrences on the far side of two arrow domains. H uses U once, in X→U, on just such a path. A split A ≤ B means closed terms e:A→B, d:B→A with d(e x) =βη x for a fresh x:A. All types here are closed and finite. Identities are at the displayed type, with composition written in mathematical order. Term and type η are both used. All substitutions avoid capture.

## A second route using the same split

Instead of changing T, test arbitrary semantic inputs to the open split. Choose a closed type b of the selector form ∀Z.Z→⋯→Z wider than every type application in e,d. At b vary the allowed candidates. Everywhere else permit all candidates. There is no compound instantiation at b, even by closed substitution. Thus both e and d pass in each policy independently of the choices at b.

Form the graph h[A]s = s[b] j ⊥ p for arbitrary closed j,p. The proposed exact test says that e(h) passes T iff **one** candidate Q permitted at b supports both j:Q→T and p:P(Q). For the converse apply d and use the split at this very h. At an unrestricted result tag choose the answer predicate excluding the exact record of b,j,⊥,p. This probes all closed T without assumptions on T's subtrees or on how a step is used. The graph h need not be a System F program.

Change just the menu at b. Compare a policy permitting countable predicates and the total predicate with one adding an uncountable predicate X. Make p enumerate X by packing arbitrary inputs. Use j to forbid the total predicate by testing for a ground token. Then T must detect the added choice. Try to bound every small test in negative binder positions by closing a countable set under its actual first-order operations. Test this argument on domains with an internal quantifier, especially P(X), before inferring anything about general T.

### Test with two independently varied tags

A sharper route avoids encoding a particular uncountable set. At a second fresh tag c, use an arbitrary family of permitted candidates. Force a lower bound on Q at b by p[c]z = z and bottom elsewhere. Force the matching upper bound via j(x) = e(hₓ), where hₓ[A]s = s[c] ⊥ ⊥ (ΛZ.λz.x) in the graph model. By the exact test this j(x) passes T precisely when x lies in some candidate permitted at c. Consequently one fixed graph should pass T iff a candidate at b agrees on closed graphs with the union at c. No requirement that this union be permitted at c. Check c = b, empty menus and the use of an unrestricted result tag. This would let us compare arbitrary families while changing only two fresh instantiation choices.

### A finite syntax criterion to falsify

Set X to all graphs lacking the two keys of ∀Z.Z and ∀Z.Z→Z. At c admit just X. At b first permit every predicate differing from X on some closed graph, then add X itself. A full split must distinguish these policies. Try to show transfer for any T in which each negative universal ∀Z.S satisfies either of two conditions.

* Every domain on the result path through S uses Z only positively within that domain. Then use the existing meet lemma on the two enlargements of X by the two separate codes.
* Each such domain uses Z only negatively within it, or else has type Z→⋯→Z for some arity including zero. From a failing test pick the finite list of actual arguments. Close the list and bottom under application, then intersect with X. Finite application trees can be indexed by the type syntax itself. A diagonal union of private keys must be a closed member of X outside this closure. Negative uses survive shrinking by variance. Finite operations survive it because the actual operations are among the generators.

This criterion is deliberately local to the binders. Test the positive and negative transfer directions, the final result variable and intervening universals, both packages in the controls, and the issue that arbitrary elements of a candidate need not be closed.

## Checked reduction and membership test

[Full.lean](../formal/FrontierResearch/CarrierAmplification/Full.lean) starts from **body H** and completely arbitrary closed T. Its hypothesis uses the literal [open rule](../formal/FrontierResearch/Algebra/Law.lean) with the constructor and recursor types

    C : H(T)→T
    R : ∀Y.(∀X.(X→T)→(X→Y)→H(X)→Y)→T→Y
    R[Y] g (C p) =βη g[T] id (R[Y] g) p.

For f:X→T, the action on the body is

    H(f)t[A]s = t[A](ΛB.λj u q. s[B] (λz.f(j z)) u q).

Set k[X] f r t = H(f)t, ignoring r. Set d = R[H(T)] k. The displayed equation specializes on the **open variable** p to d(C p) = H(id)p = p. The last equality contracts the identity and uses η at both sorts, including the η expansions of the handler itself. The proof-producing normalizer in this step proves an explicit conversion. Fuel is used only for the displayed finite reductions. Thus H(T) ≤ T with e = C. The proof requires neither the reverse composite nor a transformation from full P to the H split. [C059](../research/claims/C059.md) gives the useful implication from the split to full P.

### Which choices can change

Use [the structural graph interpretation](arbitrary-carrier.md#interpretation-and-assumptions). An operand of a type application means its actual type argument, excluding types that occur only as lambda annotations. Call a closed b wide for e,d if it has more arrows on its result path than every operand in either program, and any compound type matching b by closed substitution was literally b. There are arbitrarily many such tags. Take ∀Z.Z→⋯→Z with sufficiently many arguments. Different tags can have completely independent menus of allowed candidates. Require only that every tag that is **not** wide allow all candidates. This includes ∀Z.Z, written O.

The [typing proof](../formal/FrontierResearch/CarrierAmplification/Slot.lean) tracks the actual operand at each site. A variable uses its assigned candidate. A compound operand that filled to a wide tag would be that tag and violate the width bound. Hence e and d pass. The raw open equation gives d(e h) = h for **all closed graphs h**, including graphs failing H(T). So membership of e h in J(T) is equivalent to membership of h in J(H(T)). The raw values of the programs use a fixed assignment with all unbound type variables set to O. These values stay the same when a menu changes.

### The exact request

Write W(i) for the candidates allowed at i. For closed graphs j,p and wide b put

    h[A]s = s[b] j ⊥ p.

This graph ignores its answer tag. The closed graph e h passes T if and only if some single Q in W(b) meets both following conditions.

1. For each closed x in Q, j x belongs to J(T).
2. For every legal i and every V in W(i), for each closed z in V, p[i]z belongs to Q.

Sufficiency follows by testing s at Q. Necessity uses the decoder, then tests h at O with the [recording step](../formal/FrontierResearch/ExactStep/Record.lean) and the answer excluding just the record (b,j,⊥,p). This is a candidate since that record is nonempty. If no Q works the step passes. Any failure would recover precisely b,j,⊥,p and therefore such a Q. But h returns exactly the excluded record. This proves necessity. Neither j nor p has to be denoted by a typed term.

### One graph for an arbitrary union

The [second request](../formal/FrontierResearch/CarrierAmplification/Union.lean) uses this equivalence twice. Write U(c) for the union of W(c), restricted to closed graphs. Set

    copy(x)[i]z = x
    j(x)         = e (ΛA.λs. s[c] ⊥ ⊥ (copy(x)))
    echo(c)[i]z  = z if i = c, otherwise ⊥
    query(b,c)   = e (ΛA.λs. s[b] j ⊥ (echo(c))).

In these semantic expressions the abstraction symbols denote graph constructions. At an arbitrary tag graph, the echo returns each token of z only when the tag contains the key of c. This is a positive finite test. The other operations use finite support of application, constants and projection.

For closed x, j(x) passes T exactly when x belongs to U(c). In the forward direction test the copy also at O with bottom. The outer request therefore requires that the closed members of Q lie in U(c), and echo requires the reverse inclusion. Thus the very same graph passes T exactly when **some Q in W(b) agrees with U(c) on closed graphs**. This works simultaneously for all menus. An empty W(b) fails by nonexistence. An empty W(c) fails because all candidates contain bottom. At b = c the condition says that the menu has a greatest member on closed graphs.

For distinct wide b,c and any candidate X, let W(c) contain just X. At b omit all predicates agreeing with X on closed graphs, and then add X back. Elsewhere admit everything. The [deletion theorem](../formal/FrontierResearch/CarrierAmplification/Deletion.lean) now gives one graph passing in the enlarged policy and failing in the smaller one for **every X**. The order of these quantifiers matters. Merely deleting one raw predicate would not suffice.

### A consequence for the syntax of T

Take X as in the finite syntax test above. The two codes excluded by X are closed and distinct. Each candidate obtained by adding just one is available in the smaller policy. The [meet lemma](../formal/FrontierResearch/Diagonal/Receiver.lean) transfers a test with positive domains from these two enlargements to X at once.

For the other case, [Operations.lean](../formal/FrontierResearch/CarrierAmplification/Operations.lean) takes one failed test of a binder body S with its variable interpreted by X. A failure selects a single finite path, choosing an actual closed input at each arrow and a legal tag and candidate at each universal. It ends at a variable. Take the list of term inputs on this path. Generate graphs from the list and bottom by finite application, retaining only the generated members of X as the new candidate Q. Every displayed operation Z→⋯→Z still passes. Successive applications to passing inputs are generated, and membership in X at the end follows from passage of the original operation. Domains negative in Z retain their inputs by variance. The original failed result remains outside its predicate, including when this predicate shrinks from X to Q. The induction allows enlargements of the list to ensure that one list works along the whole path.

To see Q differs from X, index application trees by type syntax t, evaluating a variable as the corresponding list entry or bottom, a universal as bottom and an arrow as application. Write v(t) for the evaluation. Form the union of the codes of t→t for all t such that v(t) lacks the key of t→t. This is a closed graph in X since all those keys differ from the two forbidden ones. If it were v(t) for some t, it would have the key of t→t exactly when it lacked it. Hence Q is available even in the smaller policy. This proof avoids any assumption that a countable set is closed under operations supplied later.

[Change.lean](../formal/FrontierResearch/CarrierAmplification/Change.lean) transfers from larger to smaller policy in positive positions and in reverse at negative positions. At a negative universal, first transfer the body at every common choice, then recover the one missing test in the larger interpretation by the preceding argument. This proves that the stated restriction on **every negative binder** contradicts deletion. No restriction on positive binders, either program, or proper closed subtrees enters this argument. The result is necessary only.

### Tests of the restriction

[Controls.lean](../formal/FrontierResearch/CarrierAmplification/Controls.lean) checks one closed sample. Put

    Num  = ∀Z.(Z→Z)→Z→Z
    L(D) = ∀B.(P B→D)→P B→D
    K(D) = ∀X.(X→X)→L(D)→X→D→X
    N    = ∀D.K(D)→Num→D.

The negative binder at X is unsafe in the sense of C031. It accepts an endofunction, covered by the new operations clause. Num is a proper closed subtree. Both program types for H at N are inhabited. For the constructor apply the H input at N and take the first map on a selected child. For the recursor instantiate its N argument at Y with a K(Y) returning the direct X input and with Church zero. Nevertheless no pair satisfies the full rule.

On [Joint](../research/claims/C097.md) and [Binary](../research/claims/C062.md) the structural hypothesis fails. In the iterator binder the domain X→A obstructs the first option and the domain P X or Bool→X obstructs the second. The control checks this together with the exact recovery and iteration conversions. None of this assumes a general exclusion for Binary. The positive body studied here is H. The restrictions need not follow from a P solution without the split.

## An alternative reduction by changing the carrier

This section is an ordinary argument. It explains the original route and does not enter the Lean theorem above.

Suppose e,d split H(T) into T. By [C059](../research/claims/C059.md) take full P at T and hence P(T) ≤ T. Conversely T ≤ P(T) by constant readers and evaluation at the identity type and term. Postcomposition P(f)p = ΛZ.λz.f(p[Z]z) preserves split pairs by βη. Iterating and composing the two directions gives mutual retractions of Pⁿ(T) and T. No use of an isomorphism between mutual retracts is justified here.

Let D bind the final variable along the result path of T. Move its universal binder to the front. Crossing another universal just permutes independent binders. When it crosses a domain L, D cannot occur free in L, so we can replace L→∀D.V by ∀D.L→V and back by exchanging the term and type introductions. These maps compose to identity by βη. Call the resulting type ∀D.U. By the same exchanges, Pⁿ(T) is isomorphic to

    Bₙ = ∀D.∀A₁…∀Aₙ.A₁→⋯→Aₙ→U.

Take i:Bₙ→T, p:T→Bₙ, u:T→Bₙ, v:Bₙ→T with p i = id and v u = id. The maps u e H(i) and H(p) d v split H(Bₙ) into Bₙ. Composition of the H action follows directly by composing the two maps in the first argument of the inner handler. The [original transfer](finite-specialisation.md#ordinary-transfer-beyond-the-syntax-test) uses the same split algebra. Now C059 gives a full P rule on Bₙ.

It matters which programs one takes. Use ordinary applications and compositions of the displayed maps **before** normalization. In the original fixed programs for the split at T, the maps for P(T) and T and the permutation of T, bound the number of universal nodes in any type application operand by m. The repeated P and H actions use only type-variable operands. So do the new telescope permutations. Evaluation of constant functions uses the same fixed identity type. In the C059 recursor at Bₙ the final specialization is at a variable. The constructor adds one application to the literal Bₙ.

A compound operand matching Bₙ by closed substitution must itself include the entire path to the final variable D. It starts with the outer universal, and a closed filling anywhere on the remaining path cannot end in that outer bound D. In particular the operand already contains n+1 universal nodes. For n larger than m the recursor has no compound match, and only the displayed literal can match in the constructor. [C031](../research/claims/C031.md) and [C032](../research/claims/C032.md) therefore require an unsafe negative binder and a positive binder off the spine using its own variable positively. The new binders are on the positive spine. The permutations preserve the other signs, bodies at negative positions and off-spine positions. Both witnesses must therefore come from T. The first restriction is subsumed by the checked deletion result. The second leaves mixed positive binders open.

This argument uses the H split to move the full rule to a new type. Recovery and iteration with a common constructor do not provide that split.

## Limits and next test

The single graph witnessing the union condition is a consequence of the stronger exact request. A uniform observing graph by itself cannot settle the problem. For example choose O = ∀Z.Z and L = H(H(O)). In the two requests above omit e both times. Apply the exact request equivalence before encoding, first at H(O) and then at L. The outer graph passes L exactly when the union is represented. At L→L the constant function returning that graph has the same property, since bottom always passes the domain. Yet L→L is inhabited by identity, which rules out an H split by [C059](../research/claims/C059.md) and [C011](../research/claims/C011.md). This is an ordinary counterexample to sufficiency of **existence of a graph**, without a typed encoder.

The actual split has to work on arbitrary first maps j, including graphs with different behavior at different handlers. Can that simultaneity exclude the remaining mixed binders, even where the two nested requests alone can be simulated by an iterator?
