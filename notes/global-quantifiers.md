# Can a fixed body force an unbounded predicate hierarchy?

14 December 2026 · 17-ARBITRARY · [Route A](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7717044515) · local base 3c9bda0f9f2c903d899443d5197231fbe2e52c1f.

## Proposed global proof and first falsifiers

Use the [exact problem](../research/problem.md) and [the open full law](../research/claims/C100.md). Fix a positive body F. Allow arbitrary finite closed T and arbitrary closed typed C,R. For a negative answer force one such T to carry all the [C108](predicate-choices.md) tests with genuinely dependent predicate quantifiers, then diagonalize past the number of binders of T. A split for the chosen body suffices as a necessary condition. C108 varies the body and does not do this.

The intended move is to carry the last predicate A into the *world* at which the recursive argument is tested. If each world can select the next predicate depending on A, even a closed occurrence of T there could keep the entire history. Require the model to check arbitrary substitution, the two η rules and both positive controls. Before believing an alternation lower bound, try to compress it by storing all child verdicts in a single predicate, then check the cost of admitting compound type arguments. Test in particular the instance T itself. A history that can be read for free by the candidate at a single zero label would defeat the proof. Compare with a uniform translation on open bodies and test for unjustified capture of a bound variable. Freeze after at most eight unsuccessful attempts.

## Why counting layers fails

1. **Fixed body.** In the [C108 semantics](predicate-choices.md#tests-of-sharpness), write G for closed graphs. Any positive section F(S,p) satisfies

       F(S,p) iff ∀Q. S ⊆ Q implies F(Q,p).

   Candidates include bottom. Sufficiency uses Q=S. If S is Π[r] for r positive and F(Q,p) is Π[k] relative to Q, this costs at most Π[max(r,k)]. In fact the negated inclusion is ∃x. S(x) ∧ ¬Q(x). Graph-indexed families of predicates can be collected by pairing. Even without positivity, guessing all intermediate verdict tables on G and checking all adjacent equations together gives a uniform bound for a fixed finite-depth local formula. One table can code all graph-indexed data. It cannot automatically code one independent table for each **predicate** on G.

2. **Additional worlds.** Suppose a universal can move to a world indexed by a predicate and a closed T can inspect that history. One cannot assume a uniform low complexity bound on the predicates allowed at a reflexive world while using the usual common zero label for compound operands. An independent falsification uses I=∀A.A→A, K(B)=F(B)→F(B) and

       e x i = ΛB. i[K(B)→B→B] (λf:K(B). x[B]) (i[F(B)])
       d t   = t (ΛA.λa:A.a).

   Here x,i:I and e:I→I→I. In the open equation d(e x) reduces to ΛB.x[B] and contracts by type η. The actual instance F(B) under arbitrary B requires the zero-label class to be closed under F at that world, whenever every such B is available there. Thus every iterate on a permitted seed is already permitted. This falsifies the general bounded-class repair. It is not a counterexample about a prescribed program that has no such instance.

3. **Model-independent control.** For a uniform action respecting identity and composition by βη and a seed R with maps both ways between R and F(R), [C028](../research/claims/C028.md) already gives a single finite U admitting **all** Fⁿ(R) by open retractions. In particular H has such an action by precomposition at the first map and seed O=∀Z.Z. From H(O) apply at O with step returning j(p[I] id), and in the other direction eliminate O. No hierarchy applying just to these layers can outrun every finite U. An open type parameter does not change to the last locally bound predicate by capture-avoiding substitution.

Freeze this route. A different test must use the actual representation at its own type, beyond separate embeddings of finite layers.

## Can earlier interpretations omit the constructor?

[Second scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7717291911). The [C099](../research/claims/C099.md) implication for P requires an allowed proper subpredicate of the carrier covering each countable sequence of members. Start at its structural tag with no choices, keeping the other required tags unrestricted. Add the interpretation of each compound operand filling to the carrier on every permitted assignment. Take unions at limits. This is an increasing sequence of *menus* even if interpretation is not monotone. At a stationary stage all instances are admitted. The process stabilizes since candidates can be restricted to subsets of a fixed set of graphs. If the only compound match is the literal carrier, this generates just the earlier interpretations. Counting only literal matches on an arbitrary carrier is invalid.

Try first to show that consecutive menus must expose an outsider at every earlier interpretation. If that worked up to stabilization it would block all proper inside choices. As a preliminary test, use a **fresh wide label** b for which the actual programs are valid even at intermediate stages. Offer exactly the earlier whole tests at b. Test whether the number of distinguished stages can be bounded in terms of the type, or whether unbounded duration itself is too weak. A wide label has a different role from the literal carrier. The following calculation separates them.

## Arbitrarily long initial segments at a single finite type

**Ordinary theorem.** Write G for the set of closed graphs in [C100](carrier-amplification.md#which-choices-can-change), κ=|G| and λ=2^κ. In the rest of this note "closed" for a graph means closed under entailment. Compare predicates on G, always including bottom. At a designated label b write W for the set of permitted predicates. At all other labels fix the menus once. For the tested type let J(W) be its predicate and put

    W₀ = ∅
    Jᵢ = J(Wᵢ)
    Wᵢ₊₁ = Wᵢ ∪ {Jᵢ}
    Wδ = ⋃ᵢ<δ Wᵢ       at limits.

A stationary stage exists before λ⁺ since each strict successor adds a new subset of G. There is a **single finite closed type S with no detached closed proper subtree** for which the first stationary stage is unbounded below λ⁺ as the other menus vary. In fact for each ordinal θ of cardinality at most λ, all Jᵢ for i<θ are pairwise incomparable by inclusion. Each has an element missing at **every** later stage. This holds with b=S itself. The order of size |θ| is supplied by the external predicates. No typed term is asserted to compute the order.

### Interpreting a fixed formula

Use four distinct legal labels a,d,c,e different from b. At a offer only A, which rejects exactly equal pairs. Use a marked, disjoint and injective graph pairing with finitary projections, as in [C107](menu-diagonal.md#single-graphs-both-signs). At d offer only the total predicate D. At c and e use the predicates below. All remaining labels, in particular O=∀Z.Z, can be unrestricted. Take b different from O. On raw graph inputs a dispatch to a label requires its positive key, giving the specified result on that code and bottom at other legal codes. No negative test or search for a code is needed inside a graph.

For a formula with membership atoms, conjunction, negation, graph quantifiers and quantification over predicates at specified labels, define a type and a graph under parameters A,D. The graph does not read the candidate chosen at a label. Its membership in the type is the truth of the formula.

* For an atom X(t) use type X and graph t, with **two** applications of the negation clause below. Graph expressions t use pairing, projections, application and fixed closed parameters.
* To negate a test (B,u) take B→A and y ↦ pair(y,u). If u passes B this map fails on u. Otherwise it passes on every permitted y.
* For conjunction of (B,u) and (C,v) use (B→C→A)→A and h ↦ h u v. If either test fails, the handler returning pair(pair(s,t),pair(u,v)) on s,t passes the arrow test and rejects the supplied pair.
* For universal graph quantification use D→B and abstract the graph argument. For universal predicate quantification use ∀X.B and dispatch to the specified label. Other labels return bottom, which passes every type. Existentials and the ordinary connectives expand into these operations.

Bind A and D by ∀A.∀D at the outside and guard their applications at a and d respectively. This proves the formula interpretation by induction, including vacuous quantification over an empty menu. Only the candidate performs equality checks. All graph constructions preserve finite support at each token. The double negation at atomic occurrences keeps A free under a predicate binder even when the body is just an atom.

### One fixed formula and its graph

Choose any well-order ≺ of a family C of subsets of G with order type θ. At c supply a predicate R for each member of C, with separate nonbottom records for each y∈G and its membership bit in that member. At e supply a predicate P for each edge of ≺, with disjoint left and right fields encoding membership in its two endpoints. Outside the indicated fields accept bottom and reject other graphs. Equivalently use the following notation, with i either 0 or 1 and graph variables x,y ranging over G.

    Rᵢ(x)  = R(pin(i,x))
    Pₗ(y)  = P(left(y))           Pᵣ(y) = P(right(y))
    Seen(U) = ∃Q at b. ∀y. (U(y) ↔ Q(r(1,y)))
    First(R) = ¬Seen(R₁) ∧
       ∀P at e. ((∀y. Pᵣ(y) ↔ R₁(y)) → Seen(Pₗ))
    Φ(i,x) = ∃R at c. Rᵢ(x) ∧ First(R).

Use the type S just constructed for Φ. Its graph family r(i,x) is a raw fixed point of the displayed graph construction with r as parameter. More explicitly, curry the bit and x, call the resulting graph operation L, and take r=u u for u=λv.L(v v). Abstraction in the graph model is justified by finite dependence, and the equation follows on closed inputs by application. This is the [C107 diagonal](menu-diagonal.md#single-graphs-both-signs), with no System F fixed point assumed. The well-order appears only in the candidate menu at e. In particular L does not decide ≺ or even equality.

Read the projection of Q as {y | Q(r(1,y))}. Thus r(i,x) passes S exactly when there is a least member of C missing from these projections and its bit at x is i. At stage α<θ precisely the members indexed below α are already present. This follows by transfinite induction, with literal union at a limit. The new predicate supplies the entire signed code of member α. Distinct codes differ at some x, giving an outsider **in each direction** by using the two signs. From θ on all codes have been seen, so neither sign of any query passes. Every predicate from the named prefix still has an outsider. There is no assertion of stationarity at θ.

The [finite checker](../experiments/global-quantifiers/orders.py) builds this type from the formula. There are 179 type nodes and six universal binders. Every proper subtree has a free variable when detached. This also follows directly from the negation and conjunction types, use of D, and the two enclosing binders. Consequently a nonvariable operand specializing to S must literally be S. Taking b=S is valid for the semantic sequence. It does **not** give permission to instantiate at a literal S while Jᵢ is missing from Wᵢ. The fixed auxiliary labels may be chosen wider than every operand of the two original reader controls. One must still avoid an actual operand equal to S before invoking their typing at b=S. Taking all the labels fresh and wide instead avoids this issue entirely.

## Consequence for every representation of one body

Take the following **one fixed** body, using S above and [H](../research/claims/C100.md).

    F(X) = ∀Z.(S→Z)→(H(X)→Z)→Z.

Its sole X occurs positively, under four arrow domains. Suppose T is any closed finite representation with closed constructor C and full recursor R. Use the full equation on independent variables, including g[T] id and R[Y] g. The H action on f precomposes each handler by postcomposition on the first map. Act on F by leaving its first branch unchanged and precomposing the second branch by this H action. At identity both actions are identities by the two β and η rules. Therefore

    d = R[F(T)] (ΛX.λj:X→T.λu:X→F(T).λp:F(X). F(j) p)
    d (C p) =βη F(id) p =βη p.

This is the [C100 reduction](carrier-amplification.md#checked-reduction-and-membership-test) with the extra branch. Use fresh wide labels for **all** special tests, including b. Each operand in C,d at a compound type thus has unrestricted permission, and a variable carries an already permitted choice. This handles arbitrary instantiation including nonliteral patterns. The particular raw graphs of C,d are independent of the menus. Interpret the split under each policy using soundness on all closed graphs. For the usual sum injections write

    s(x) = C(inl x)       k(h) = C(inr h).

Then J(W) at s(x) is exactly membership of x in S, and J(W) at k(h) is exactly membership of h in H(T). In one direction apply the appropriate permitted function argument to an accepted input. Conversely apply d, then use answer label O with the corresponding branch predicate, identity on that branch and bottom on the other.

In the order construction use s(r(1,y)) in place of r(1,y) when reading Q. In the raw fixed point the compiler now has the graph of s as a constant. Consequently **every representation** has the arbitrarily long incomparable prefix at T, read at s(r(i,x)). This needs only the open split. Even a single fixed finite type S, with no such split assumed, already has that prefix property.

### What must happen afterwards

There is a further obligation at a stationary stage. Write J for the current carrier predicate and W for its menu at b. Since J∈W, the following argument requires no identification of b with the carrier. Define E(b,j,p) as k applied to the graph sending [A],h to h[b] j ⊥ p. The [C100 exact request](carrier-amplification.md#the-exact-request) proof applies verbatim by the preceding membership equivalence. It asks for some Q∈W with j[Q] ⊆ J and **every** legal reply of p in Q. At O the unrestricted answer can reject just the recorded quadruple, so the converse does not presume p is typed.

Use the [C107 graph operations](menu-diagonal.md#single-graphs-both-signs) with k in place of its encoder. They give graphs And(v,t) and Ne(x,y) whose J tests are respectively the conjunction of the two J tests and x≠y. For any sequence of elements of J, let p return its nth member on the nth of countably many distinct legal type codes outside all exceptional labels and bottom on all others. Use the raw fixed point

    w = E(b, λv. And(v,Ne(v,w)), p).

If w fails J, the candidate J itself meets the exact request. Thus w passes. A witnessing Q contains the sequence, is included in J, and omits w. In particular the earlier predicates properly inside J cannot be bounded by any countable family of proper subsets of J. For such a family pick one element of J outside each bound and apply the sequence assertion. This is the [C099](../research/claims/C099.md) countable coverage conclusion at a **fresh** label, derived here from the H branch alone.

All those earlier inside choices must come from **after the entire named prefix**. No member indexed below θ can be one of them, even when |θ|=λ. In particular the first stationary stage is at least θ+ω₁. Otherwise the available suffix is countable. This is consistent with the upper bound λ⁺ since λ is infinite and at least ℵ₁. After exhaustion every named query fails and the remaining graphs can still change. Duration alone gives no contradiction.

## What the two original packages can observe

Here is an independent lower bound at the actual Joint and Binary types. It uses orders on **G** rather than on its powerset. It changes no type, constructor or program. Work separately for the two readers R. The common type skeleton is

    K(B) = ∀X.(X→B)→R(X)→B
    L(B) = R(B)→(K(B)→B)→B
    Q(A) = ∀B.(B→A)→(A→B)→L(B)→A
    N    = ∀A.(Q(A)→A)→A.

Choose a well-order < on a subset of G. Vary W at b and put U=⋃W. Use distinct, nonbottom, injective records. At d offer only B rejecting Bad(t,p) when p is the exact constant reader returning t and rejecting Equal(k,k). At c offer only A rejecting Neg(t,t) and Pos(x,src(y),l,l) when y<x. Other graphs pass. Use fresh wide labels disjoint from O. Write dec for the projection from src.

    k(t)[Z] u p    = Bad(t,p) at b, bottom at all other labels
    l(t) p v       = v k(t)
    r(x)[Y] h      = h qₓ at c, bottom at all other labels
    qₓ[B'] f g l   = Neg(r(x),g ⊥) at b
                   = Pos(x,g ⊥,l,l(r(dec(g ⊥)))) at d
                   = bottom elsewhere.

In the formula for Pos the third field is the actual argument l and the last uses the previously defined function t ↦ l(t). Use a raw fixed point for r. The singletons at d and c are independent of W and of the interpretation of N.

* At K(B) the graph k(t) passes exactly when t∉U. A constant reader passes at X exactly when t∈X. For the quantified reader test it on O and bottom and for the Boolean reader on bottom. The constant graphs have different arities. Use the appropriate one in Bad for each control.
* At L(B), l(t) passes exactly when k(t) passes. If k(t) fails, choose the function v(k')=Equal(k',k(t)) and the bottom reader.
* At N, r(x) passes exactly when qₓ passes Q(A). If a particular choice of B',f,g,l refutes qₓ, the handler evaluating on that fixed tuple passes Q(A)→A. Conversely apply the passing handler.
* At b an illegal Neg record is attainable exactly if r(x)∈U, using constant g and the other inputs bottom. At d an illegal Pos record is attainable exactly when some y<x has r(y)∉U. Use constant g returning src(y), allowed in B, and the passing l(r(y)). In reverse the fields force this very y and that very function.

Thus J(W)(r(x)) iff r(x)∉U and every y<x has r(y)∈U. At the ith element of the well-order, its graph is accepted precisely at stage i. Induct on positions. Before i a predecessor is missing from the union, at i all predecessors and no copy of this graph are present, and from i+1 on the graph is in the union. In particular the stage predicates are distinct for arbitrarily prescribed lengths of cardinality ≤κ. The [Joint](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) and [Binary](../formal/FrontierResearch/SharedIteration/Example.lean) recovery and iteration equations continue to hold with the fresh labels. Neither is being credited with a full recursor. [C097](../research/claims/C097.md) excludes it at Joint.

## A larger lower bound on the number of comparable choices

An additional fixed test makes the suffix condition strictly more demanding in cardinality. It counts **comparable** predicates, allowing either direction of inclusion. This argument does not by itself improve the bound on the lower side separately.

**Claim.** There is a fixed positive body B for which every open split B(T) ≤ T has the following property. For each θ<λ⁺ choose the preceding menus and the fixed auxiliary menus below, all special labels wide for the two programs. The earlier-interpretation sequence for T has the incomparable prefix above. At its first stationary stage δ, **more than κ distinct predicates among Jᵢ for θ≤i<δ are strictly comparable with Jδ**. In particular δ ≥ θ+κ⁺. The full law for B suffices. There is no contradiction with δ<λ⁺, even if λ=κ⁺.

### A uniform selection on small components

Take two further labels offering respectively all subsets of G and the edges of a well-order on these subsets. As above, store membership as a field on nonbottom records. Use a new record injection for ordered pairs of graphs. Quantifying over a subset of G thereby permits quantifying over a table with graph indices z and graph entries y. All fields are read by membership, paired graph expressions, Boolean connectives and the two kinds of quantification already compiled. The order of tables compares **the subsets coding the tables**, using their edges. It is fixed before the iteration begins.

Let a graph parameter p specify the filter

    K(P) iff P(p 0) and P(p 1) are both false,

where 0 and 1 are distinct graph selectors. Let V be the subfamily of W satisfying K. All references to members of W below use quantification at b, with equality and inclusion interpreted on G. Define E to consist of those P in V which are comparable by inclusion with at most κ members of V, counting P itself.

Here are explicit definability details. A table has an active bit at z and a bit for each pair (z,y), encoded in disjoint fields. It represents the family of rows at active slots, with row membership read at the pair field. To say that a table enumerates a given family, require every active row to agree at all graphs y with some member and every member to agree with some active row. Duplication is allowed. A family has such a table iff it has size at most κ, also for the empty family. Thus E(P) is a fixed formula by using the family of members of V comparable with P. No quantification over arbitrary families of predicates occurs here.

In the undirected comparability graph restricted to E, the component of P∈E has size at most κ. Each vertex has at most κ neighbors. Close a singleton under neighbors a finite number of times, then take the countable union. This uses ordinary set theory with choice. The component is definable by membership in **every** table representing a subset of E containing P and closed under neighbors in E. Indeed paths stay in any such family, and there exists a table for the component itself. One can express the table condition directly by requiring each active row to be in E, P to be a row, and every E-neighbor of every row to be a row.

Choose the least table enumerating exactly this component. The order is over all subsets, so different encodings of the same family cause no ambiguity. Mark P at z if P∈E and row z of that least table is active and equals P. Comparable elements of E have the same component and hence the same chosen table. For **one fixed z** the marked predicates therefore form an antichain. Every element of E has a mark at some z. This is a single finite formula Mark(P,p,z), independent of W, the order and the carrier.

### A positive query eliminates every such mark at the carrier

Compile the formula

    Ψ(X,p,z,u) = ∃P at b. Mark(P,p,z) ∧ P⊆X ∧ ¬P(u).

Here inclusion is ∀y. ¬(P(y) ∧ ¬X(y)). Only X is free at type level. The graph parameters p,z,u enter the test graph alone. The two negative signs on X in inclusion, the paired negative signs around an existential, positive conjunction and the double negations on atoms give a **positive** occurrence. Call this type L(X). Take

    B(X) = ∀Z.(L(X)→Z)→(F(X)→Z)→Z

with F as above. The action on L is the ordinary variance action. On a positive occurrence use the supplied map, on independent types identity, on an arrow precompose with the opposite-variance domain map and postcompose at the result, and under ∀ abstract the fresh type again. This sends identity to identity by structural induction and both η laws. Thus the same open split argument works. For the sum, both injections reflect and preserve membership as before. Use the composite injection through the F branch when forming the signed queries.

Let J=J(W) with J∈W. Fix p,z. Apply the encoder to the left injection of the graph for Ψ with parameter u, and take the raw fixed point in u. Consequently

    u∈J iff some P∈W marked at z satisfies P⊆J and u∉P.

If J itself were marked at z, the only marked subset of J would be J. This makes the right side equivalent to u∉J, impossible. Hence J∉E. In fact the same proof works for any uniformly expressible antichain in place of the marks. Replacing the numerical bound by a requirement about one chosen comparable pair would miss this uniformity.

At stationarity supply p with outputs s(r(0,x)) and s(r(1,x)) for one fixed x, using the composite branch injection and the actual encoder in s. A graph dispatch at two distinct selectors suffices. Both signs fail on Jδ. At least one passes on every Jᵢ with i<θ. Thus Jδ belongs to V and no named prefix member does. Since Jδ∉E, over κ distinct members of V must be comparable with Jδ. Removing equality leaves the same strict cardinal lower bound. All are drawn from the suffix. This proves the claim.

## Independent checks and scope

Independent readbacks checked the normal split with its actual operand, both sum injections, the positive action, the compilation and ordinal induction, both unmodified reader examples, and the definition and selection of small components. The review of the sequence argument required the clarification that the dispatch labels used there are unrestricted. The control calculation uses the correct constant **separately** for each reader. Testing the two different arities by a common unrestricted Bad record would not justify the argument.

Run from the repository root with Python 3.13.13. No dependencies or seeds are needed.

    python3 experiments/global-quantifiers/orders.py
    python3 experiments/global-quantifiers/components.py

[Orders](../experiments/global-quantifiers/orders.py) compared the quantified formula against direct first-missing selection for all 65 ordered subfamilies of the four subsets of a two-point set and all 16 projected menus. All 1,040 comparisons passed, also with duplicate rows. The 196 named stages and the exhausted cases passed. The separate type-tree traversal counted the nodes and checked closure, use of binders and absence of detached closed proper subtrees. [Components](../experiments/global-quantifiers/components.py) compared intersection of closed subfamilies with path traversal for all 256 families of subsets of three points at eight degree bounds. All 2,048 comparisons and 5,760 marks passed, including the diagonal bit test for every assignment of bits to marked elements. The four masks 1,2,3,5 have local bound three counting the vertex itself but component size four. Tables in this check have eight slots. The equal infinite cardinal bound uses the separate countable-union proof.

    1ce6f63733b858b3341e581ff2b37f4460fac5aed8b8481eee3218bfb26cfb62  orders.py
    17766518ba1e26e87b41a92c8971e188db085e8afa1dc1fc037ca7bf95d7da24  components.py

These finite checks cover formulas, type syntax and the combinatorics of marking. They do not implement a finite model of System F. All new mathematical arguments here are ordinary arguments. No new formal theorem or solution of TLCA 17 is claimed.

### Why the lower bounds alone cannot decide the problem

The [raw least predicate](menu-diagonal.md#what-raw-graphs-can-already-do) of C107 supports the very same argument for B. In this comparison take J(W) to be that least predicate instead of an interpretation of T. Its constructor and decoder preserve their tests and satisfy the open inverse on all closed graphs. Hence both injections, the signed prefix, the omission at a stationary menu and the antichain exclusion apply unchanged. The raw recursion equation is available at the unrestricted label O. This is **not** a System F typing judgment for those maps. The literal gap in C107 concerns that particular predicate, and does not exclude all encodings.

Freeze the attempt to derive a contradiction just from the number of stages. The remaining question is whether a **finite typed implementation** of the open inverse can supply the distinctions used by the two branch tests on every input, including values outside any selected coding. The original problem remains open.

## Can a finite type recognize the entire least predicate?

**Ordinary result.** Yes, in the following precise sense. For every fixed positive body H₀(X) with no other free type variables, there is a finite closed System F type U and two raw graphs i,d₀, independent of the varying menus, such that on **all** closed graphs x

    i(x) passes U   iff   x belongs to M
    d₀(i(x)) = x.

Here M is the [C107 least predicate](../formal/FrontierResearch/MenuDiagonal/Least.lean) for H₀ under the current policy. Keep a,d as in the formula interpretation and O unrestricted. For B above, no monotone map sending every passing U-value into M can recover even two particular passing inputs of i.

### Construction

Write c(t) = λs.s s t for the [raw constructor](../formal/FrontierResearch/MenuDiagonal/Raw.lean). The definition of M, restricted to closed graphs, is exactly

    ∀Q at O. (∀t in G. H₀(Q,t) ⇒ Q(c(t))) ⇒ Q(x).

Every candidate includes bottom. H₀(Q,t) means that t passes the given body with X assigned Q. Extend the formula interpretation by this one atom. Use the literal finite body with Q substituted for X avoiding capture, the graph t and the usual double negation. This works even for bodies with internal universals, whose menus stay unchanged. The assignment in a type test uses the chosen predicate alone. Expand implications using conjunction and negation. Let U be the resulting type, including the two outer universals, and i₀(x) its graph guarded at the legal codes a and then d.

Choose legal codes u,v distinct from one another and from the code of a. Write w for their union. [Closure](../formal/FrontierResearch/Model.lean) is by single-token entailment, so this is again a closed graph. By the [private keys](../formal/FrontierResearch/Diagonal/Code.lean), w has both keys and lacks the key for a. No legal code has both. Define

    i(x) r = i₀(x) r ∪ (x if r contains both keys, bottom otherwise)
    d₀(z) = z w.

The condition uses two positive tokens, so abstraction preserves finite support. The extra summand is invisible on every legal argument. At w the first summand is bottom and the second returns x. This proves both assertions without a type derivation for either graph.

### What a decoder would have to preserve

Write hi for the graph of all tokens. It returns hi on every argument. It passes A since a marked pair has a fixed header and cannot be hi. Every compiled formula after the two guards ends in A along the result spine, including the double negations on atoms. So hi passes that inner test. In i replace the payload after the two guards by hi and also replace the two-key payload by hi. The resulting single graph y passes U and bounds **all** i(x) by token inclusion, since the guards are unchanged and abstraction is monotone.

In a Church sum with unrestricted answer label O the injections of bottom have no common passing upper bound. Indeed, test at O with candidate {bottom,u,v} and two constant handlers returning u and v respectively. Both handlers pass. An upper bound would have to return a member containing both incomparable codes. There is none.

For H₀=B, take x₀=c(inl bottom) and x₁=c(inr bottom). They belong to M by closure. A common upper bound in M would be sent by the C107 raw decoder to a passing common upper bound of the two injections in B(M). This is impossible by the preceding test. A monotone decoder of the proposed i into M, correct just on x₀ and x₁, would produce exactly such a bound at y.

This argument also applies directly to **any** proposed open split of B(T) into T. A passing common upper bound of the two encoded injections is impossible, since application of the typed decoder is monotone and its open equation holds on arbitrary graph inputs. More generally a split reflects existence of a passing upper bound of any family in the image. In particular, if the two outputs are bottom on every legal outer code except a, and at a are bottom on every legal second code except d, a bound in U can be formed even for arbitrary behavior off legal codes. Take their pointwise union and add the two-guard branch returning hi. At the guarded pair this returns hi and at the other legal pairs it returns bottom. Unions commute with application in the **function** position. This rules out the whole indicated support restriction.

### Control on a type with an actual open inverse

Let V be any fixed finite closed type with its label unrestricted. Put U′=∀Z.(V→Z)→Z. The typed maps

    j x = ΛZ.λh:V→Z.h x
    p z = z[V] (λt:V.t)

satisfy p(j x) =β x on an open variable. Their graph interpretation preserves and reflects membership. A second graph j′ keeps j only at a, returning bottom at other legal labels, with the same invisible two-key return of x as above. Then j′ still preserves and reflects membership. If x fails V, the handler t ↦ pair(t,x) passes V→A but fails at x. Also d₀(j′(x))=x. Yet the one-guard version of y bounds its image inside U′. For V a Church sum this precludes any safe monotone inverse of j′ on the two injections. The genuine typed j on the very same U′ has no such passing bound on those inputs, by p. Thus this test distinguishes implementations and cannot be inferred from recognition alone.

An independent readback checked the formula expansion, the unused two-key argument and the common-bound argument. It sharpened the inverse obstruction to the two displayed inputs. The support extension follows by pointwise union. The control uses a separate unrestricted label for the literal V, which is possible by choosing the auxiliary labels fresh.

**Open gap.** Actual typed constructors can use many legal labels, as j illustrates. Does the recursive occurrence in B force loss of a required distinction at some legal tests for every finite T and every typed encoder? No such inference is established. The answer for arbitrary representations and the original full law remain open.

## A safe inverse on a whole finite Church type

A different choice of the **raw constructor** removes the common-bound failure. This is an ordinary semantic construction for every fixed positive D(X) with no other free variables. It gives a genuine retraction of a least predicate into a finite type. Its direction is important.

    T = ∀Y.(D(Y)→Y)→Y
    i maps M into T          d maps T into M
    d(i(x)) = x              for all closed graphs x.

M below is formed with a new constructor c, different from the self-application constructor of C107. Only O needs to be unrestricted. The maps are uniform in the policy. Nothing here supplies their System F typings.

### A constructor with two readings

Use [graph abstraction and application](../formal/FrontierResearch/Tags/Meaning.lean). Choose incomparable tokens k,l, for example different type keys. Let ↓ denote closure under entailment and let brackets mean a gate returning bottom unless the enclosed positive condition holds. Define

    m s     = [l∈s] hi
    c(p) s  = m s ∪ [k∈s] p
    a(x)    = x (↓{k})
    b(x)    = ↓{cod t | t∈x, t∉m, k∈↓(dom t)}.

Here t ranges over tokens. The two exclusions used in this construction, membership outside m and later outside c(hi), are fixed tests of a token independent of all variable arguments. Both readings are continuous. The marker m is principal, generated by the arrow token with domain [l] and codomain ground, since ground entails every token. Hence m⊆x is itself a finite positive test.

For every p, a(c(p))=b(c(p))=p. For b, all selected codomains belong to p and each v∈p is witnessed by the token with domain [k] and codomain v. In addition, m⊆x implies c(a(x))⊆x. Indeed x on any s containing k includes its result at ↓{k}, and the marker is already present. Apply graph η.

### Extending a fold off the constructor image

Write D(f) for the usual structural action on raw graphs. For each h take the least fixed point in r of the following operation, writing rₕ for the fixed point.

    r(x) = [m⊆x] h(D(r)(a(x)))
           ∪ (x ∩ h(D(r)(b(x))))
           ∪ ↓(x ∖ c(hi)).

All operations preserve finite dependence jointly in their varying arguments. In particular intersection uses both finite witnesses, and the variance action uses application and abstraction even for contravariant subexpressions. Iteration from the constantly bottom function and union over the natural numbers thus gives a continuous operation in h,x satisfying the equation. Equivalently, each token of the union is present at a finite stage, and each finite demand on the union is witnessed at one stage. All three summands are closed. This gives a raw graph by abstraction.

Immediately rₕ(bottom)=bottom and

    rₕ(c(p)) = h(D(rₕ)(p)).

The first summand gives the whole right side, the second lies in it and the third is empty. The crucial additional fact is **r_c(x)=x for all x**, including those outside the image.

For the upper inclusion each iterate at h=c lies below identity. The action is monotone in the supplied graph by positive token dependence and sends identity to identity by η. Thus when the marker is present the first summand lies in c(a(x))⊆x. The other two are always included.

For the reverse inclusion use the following observation. If f preserves every token of size at most n on every input, so does the action of f for either polarity of a type of uniform variance. Induct on the type at fixed n, using the identity on independent pieces. For an arrow token t observed in a function, supply ↓(dom t) to the transformed function. The argument transformation retains all the required domain tokens. Monotonicity then gives cod t before the result transformation, which retains it too. For a universal the tag is passed unchanged and the result argument is the same. This induction works also for ground, whose codomain is ground. Use ordinary tree size with the size of every proper subtoken strictly smaller.

Now induct on the size of t∈x. Outside c(hi) the third summand supplies it. Inside m the second supplies it since every c-value contains m. In the remaining case k∈↓(dom t), and cod t belongs to b(x). Here t cannot be ground. By induction and the observation, D(r_c)(b(x)) retains this strictly smaller codomain. Applying c restores t and the intersection with x keeps it. This finishes the proof. The two readings have separate roles. Requiring a whole marker everywhere would lose tokens of partial inputs, and using the larger reading in the first summand would not justify the upper inclusion.

### Passage and the exact loss at the next step

Form M by intersecting all candidates Q with c[D(Q)]⊆Q, as in C107. Positivity gives c[D(M)]⊆M. Set

    i(x)[Y] h = rₕ(x)          d(z) = z[O] c.

For any allowed answer Q and passing algebra h, the candidate M ∩ rₕ⁻¹(Q) contains bottom and is closed under c. For an input passing D of this smaller candidate use inclusion into M, the action taking it to D(Q) via rₕ, and the fold equation. Thus i maps M into T. At O choose M itself, giving passage of d on the **whole** T. The all-input inverse follows from r_c=id. In particular the projection e=i∘d is idempotent.

Let K be the actual typed Church constructor

    K(p)[Y] h = h(D(λx.x[Y] h)(p)).

On all graphs, K(D(i)(p))=i(c(p)) by composition of the action and the fold equation. Also d(K(p))=c(D(d)(p)). The map a sends M into D(M) by the C107 restriction argument, using a(c(p))=p. Consequently the natural proposed decoder D(i)∘a∘d is safe on all T and returns **D(e)(p)** on K(p). The required return is p.

In fact the obstruction persists for every decoder that factors through **all** legal observations z[Y] h of K(p), allowing arbitrary closed h. Take z₀=bottom and z₁ the nonempty graph returning hi just when the input contains two distinct type keys. Both pass T, since they return bottom at every legal code. They have the same observations, d sends both to bottom and e(z₁)=bottom. For each body below there are distinct passing inputs p₀,p₁ to K such that D(λx.x[Y] h) identifies them for every legal Y and every h.

* For the readers P and Bool→X use the constant readers returning z₀ and z₁, with their respective arities. This tests exactly the bodies of [Joint](../research/claims/C097.md) and [Binary](../research/claims/C062.md). For each actual package N repeat the choice of z₀,z₁ at N. The actual make(p) at a legal answer Y distinguishes them even by the single raw handler q ↦ q[Y] id id (λr t.t (ΛX.λu p.p)). Indeed the iteration field receives the selector and supplies it with N, the recursive map and p, so the result is p itself. This uses the [Joint field](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) and [Binary field](../formal/FrontierResearch/SharedIteration/Example.lean) separately. The handler passes at a total answer candidate. Both packages also have their own typed open decoders. At the simple Church type for P, [C013](../research/claims/C013.md) already rules out **every** typed split.
* For B take the two right injections into the H branch. Use the H input sending [A],s to s[O] (λx.zᵢ) bottom bottom. This passes by choosing the bottom-only predicate at O for the hidden variable. The two inputs differ by projecting both injections and using the graph handler returning the first map applied to bottom. The H action postcomposes exactly that map, giving the stated identification.

The K outputs therefore agree at all those observations even as the input graphs differ. They are distinct raw outputs. At the union of the two codes whose keys define z₁, with the identity algebra as a raw argument, evaluation of the children gives bottom and hi respectively, distinguished by the same projections. A typed program can also pass an entire polymorphic value as an argument.

### Testing the step with its actual first map

In addition allow every candidate at the literal type label T. For a graph g define f by the least continuous fixed point

    f(x)      = [m⊆x] g[T] id (f∘d) (D(i)(a(x)))
    R[Y] g z  = f(d(z)).

The same finite-dependence argument applies. **R passes the full recursor type** under these policies. Indeed fix an allowed answer predicate Y and passing step g. Put Q={x∈M | f(x)∈Y}. It contains bottom. For p passing D(Q), c(p) belongs to M. At tag T supply g with candidate i[Q], which contains bottom since i(bottom)=bottom. This is a subset of the passing T-values, so identity passes the first map. The recursive map f∘d takes i[Q] into Y by d∘i=id. The last argument D(i)(p) passes D(i[Q]) by the action. Thus c(p) belongs to Q. Leastness gives Q=M and hence passage on every passing z.

The exact computation on arbitrary graph inputs is

    R[Y] g (K(p)) = g[T] id (R[Y] g) (D(e)(p)).

The only change on the right is the projected last argument. For either reader or B this fails the required law even with **passing inputs**. Use the unrestricted policy, answer D(T), the typed step sending X,j,u,p to D(j)(p), and p₁ above. The required result is p₁ and the computed result is p₀. Here e(z₀)=e(z₁)=bottom. This failure concerns this specific graph R. It does not exclude a different recursor.

### Exact domain of the equation

Under the unrestricted policy, for **every** positive D and each passing p, the required equation for this R holds for all passing steps and answers iff D(e)(p)=p. Sufficiency is the computation. Necessity uses precisely the typed step above. This characterizes a class of inputs, without changing the open problem's quantifiers.

There is an exact description of the corresponding carrier fragment. Among passing values, K maps the fixed points of D(e) bijectively onto the **nonbottom** fixed points of e. Indeed e(K(p))=K(D(e)(p)) by the two computation rules for i and d. The proposed decoder is a left inverse on fixed inputs, and d(K(p)) contains the nonempty marker. Conversely M equals {bottom} ∪ c[D(M)]. The right side lies in M and hence is itself closed under c by positivity, so leastness gives equality. For any nonbottom passing z=e(z), d(z) must therefore equal c(q) with q passing D(M). Thus z=K(D(i)(q)), with D(i)(q) passing and fixed by D(e). This also covers constant bodies.

Taking only those fixed carrier values as a **literal** interpretation of a finite closed type fails. The [C107 gap witness](../formal/FrontierResearch/MenuDiagonal/Gap.lean) returning hi on hi alone passes every closed finite type under the unrestricted policy. Every legal code is different from hi, so d and then e send that nonempty witness to bottom. The fixed values cannot be the entire interpretation of any such type. Re-encoding them or admitting extra values still requires an argument.

An independent adversarial review checked compactness of the marker, the upper inclusion, the induction at ground, closure of the restricted candidate, the all-graph equation, the recursor restriction and the two iteration fields. These are ordinary proofs. The new result closes the gap between a membership test and a safe retraction **of M into T** for this choice of c. It leaves the reverse composite e, hence the original question, open. The next decisive issue is whether a typed representation can retain and recover the parts of arbitrary carrier arguments invisible to the algebra observations while still supporting the full step with its identity first map.
