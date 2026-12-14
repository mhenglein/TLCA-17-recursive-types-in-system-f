# Can a family of requests cover a whole unknown carrier?

14 December 2026 · 17-ARBITRARY · A111 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7696730212) · Base 5001d480e298c051344aebbca4bd3ce4d2a4a3b9

## Route before implementation

Return to [C100](../research/claims/C100.md) with ordinary single graphs. Assume an open H(T) ≤ T split e,d. Use one fixed fresh tag c with a candidate rejecting exactly the records that store two equal arguments. A fixed nonempty header prevents accidental rejection of bottom. Write J for the interpretation of T. Use the same raw encoding E(b,j,p) of the semantic request as in C100. On every legal tag b this tests whether some allowed predicate Q at b satisfies both requirements below.

    j maps closed members of Q into J
    every actual reply of p belongs to Q

The menu must be free outside the C100 wide tags. Confirm access at a legal tag even if it is narrow. In particular at O every predicate is available. The identity first map there lets a reader require one or many inputs to pass J. Use O and c for a conjunction, since both menus are inhabited. For a universal test at tag a use a reader replying f z on that tag only, requiring J(f z) throughout the union of the menu there. An empty union is allowed. At c, using a copy of the pair inside the reader, test x ≠ y through membership in J. The raw graphs themselves must use only positive finite observations, with inequality checked in the external predicate.

### One value for a family

Take arbitrary closed semantic families j(z), p(z) and every closed z in the union at a. Suppose for each z there exists a Q at b supporting both maps as above. Try to build a single closed w passing J such that for every z there is a supporting Q for which w is absent from the image under j(z) of the closed part of Q. The choices may vary with z. The witness w should be given by one graph independent of T, d and the other menu choices. In particular take a unrestricted, so z can be any closed graph, not only a countable family.

Refine the families to j(w,z),p(w,z). Require supporting choices only for every **failing** w. Take a raw fixed point of the universal test applied to E at the modified first map taking v to the conjunction of J(j(w,z)v) and j(w,z)v ≠ w. If w fails, every actual supporting choice already avoids w, so the fixed point passes. Hence some passing w has all the required avoiding choices. No fixed point of a typed function is assumed. Try to use mandatory outputs at passing w to contradict this conclusion.

### A negative test and its limit

At arbitrary b try to recognize nonmembership in the union at b by sending a pair of x and the arbitrary input to the unequal-pair predicate via a reader at b. Nonmembership in the intersection at b similarly uses an existential choice of Q whose members all differ from x. Compose either reduction with an alleged graph reduction from J to the corresponding predicate and take a raw fixed point. Test also the case of J itself allowed at b, including the unrestricted b = O. One permitted predicate need not be the only one. A new tag with a private copy of J changes the interpretation being tested.

Look for a way to realize a sufficiently large fixed family without this circular assumption. Test against both recovery and iteration examples. As a further control consider the least predicate containing bottom and marked pairs of passing H-inputs, with a raw recursive map guarded by the header. Check whether the abstract membership laws already admit an interpretation without finite type syntax. If so isolate the required finiteness argument.

### Refinement before checking the raw control

Use a simpler guard than the marker. For an arbitrary positive body F, let μ be the least candidate containing C(p) whenever p is closed and passes F(μ). In the raw graph language set

    C p = λs.s s p
    D x = x (λs p.p)
    A(i,g) = λs p.g[i] id (λx.x s) p
    R(i)[Y] g = λx.x A(i,g)

Here i is a legal label with every predicate allowed. The term x is in head position, so both eliminators give bottom on bottom. Both computations on C(p) reduce even at arbitrary closed graph arguments. Typing at μ is by intersection of candidates closed under C. For D use the subpredicate of μ on which D passes, and for R use the subpredicate where its actual result passes the required answer. For this second step instantiate g at i with that very subpredicate. Check the whole operation, not only its values on constructors. Test the general statement with H itself. The self-application and choice of a semantic μ have no accompanying System F typing judgment.

## What holds for arbitrary carriers

[C107](../research/claims/C107.md) checks the family test and both negative tests. It also gives the raw semantic control for every positive body. The original question remains open.

### Single graphs, both signs

Use the [C100 interpretation](carrier-amplification.md#which-choices-can-change). Fix one tag c permitting just the predicate [unequal](../formal/FrontierResearch/MenuDiagonal/Code.lean), which excludes exactly the records (O,x,x,⊥), for arbitrary graphs x. Write pair(x,y) for (O,x,y,⊥). The header ensures even pair(⊥,⊥) differs from bottom. At a distinct wide tag b the menu can still be chosen arbitrarily. The computations below allow equal labels whenever their hypotheses are consistent. In particular c cannot be O since O permits every predicate. Write U(b) for the union at b and I(b) for the intersection. Restrict all comparisons to closed graphs.

The recognition equivalence is [exactAt](../formal/FrontierResearch/MenuDiagonal/Code.lean). It uses reflection of the open split on arbitrary graphs, then the recording handler of C100. The latter works at every legal label. Here a label is the code of a type closed at depth zero. Its permission relation need not have any other property.

* For J(E(b,⊥,copy x)), where the reader always returns x, the condition is x ∈ U(b). In one direction we apply the reader at O and bottom. In particular ne(x,y) = E(c,⊥,copy(pair(x,y))) passes iff x ≠ y.
* For J(E(O,id,p)) the condition is that every actual reply of p passes J. Necessity uses the first map, and for sufficiency take J itself at O. Using a reader returning x at O, y at c and bottom elsewhere gives conjunction. Replying f z on input z at b and bottom elsewhere gives universal quantification over U(b).
* For [nonmembership in the union](../formal/FrontierResearch/MenuDiagonal/Negative.lean) use E(c,⊥,p) where p[b] z = pair(x,z), with bottom at every other tag. For nonmembership in the intersection use E(b,λv.ne(x,v),⊥). Some permitted predicate at b must omit x. At an empty menu the first test passes and the second fails.
* For positive membership in I(b) apply the encoder directly to a graph returning x at answer b and bottom at all other answers, ignoring its handler. Use the bottom handler for necessity.

These are graph constructions. Constants, abstraction, application and pairing preserve finite support at each output token. A dispatch to a given label needs one key. The comparisons use only the resulting predicate membership. There is no graph calculating inequality by inspecting absence of a token.

In particular suppose f were a closed graph reducing J to U(b). Compose f with the test for nonmembership in U(b). For the resulting map L use [the raw fixed point](../formal/FrontierResearch/MenuDiagonal/Loop.lean)

    u = λv.L(v v)         w = u u = L(w).

Then J(w) iff f w is outside U(b), a contradiction. Likewise for I(b), with a possibly different w. Thus both predicates reduce strictly to J by graph application. If J itself is permitted at b, the [two strict inclusions](../formal/FrontierResearch/MenuDiagonal/Controls.lean) I(b) ⊊ J ⊊ U(b) follow on closed graphs. One cannot take a private tag with a single copy of J, ignoring the change in J caused by the addition.


### The family diagonal

Take two **single closed graphs** f,p, with j(w,z) = f w z and q(w,z) = p w z. The parameters z range over U(a), with a = O allowing all closed graphs. There is no countability assumption on the inputs and no assumption that the two families are definable by System F programs.

For each w first form the graph representing

    for every z in U(a), some Q at b supports j(w,z) and q(w,z)
    and no closed member of that Q maps to w under j(w,z).

Specifically, use the universal test over U(a) with the encoded request at b whose reader is q(w,z) and whose first map on v gives the conjunction of j(w,z) v and ne(w,j(w,z) v). The [branch lemma](../formal/FrontierResearch/MenuDiagonal/Omission.lean) tests all three properties with the same Q. Take the raw fixed point of this construction in w. Its J-membership is equivalent to the displayed condition.

Suppose now that for every **failing** w and every such z the original pair is supported by some permitted Q. If the fixed point failed, each such Q there would already avoid it because all its images pass J. The fixed point must therefore pass, and it satisfies the displayed condition. Choices may vary with z. The witness itself depends on the encoder, a,b,c and f,p. It can be used without change under every admissible policy satisfying the hypotheses.

For a graph F mapping U(a) into J on each failing w, use j(w,z) constantly F w z, q bottom and b = O. Bottom belongs to every candidate. Therefore [one passing w](../formal/FrontierResearch/MenuDiagonal/Range.lean) differs from every F w z. In particular an ordinary graph from U(a) into J cannot be onto. Taking an arbitrary family of individual constants without a single graph indexing them would invalidate the argument.

### What both packages can already do

The [field calculation](../formal/FrontierResearch/MenuDiagonal/Field.lean) uses the actual two carriers from [C062](../research/claims/C062.md) and [C097](../research/claims/C097.md). They have this common shape, with L unrestricted.

    Q(A) = ∀B.(B→A)→(A→B)→L→A
    N    = ∀A.(Q(A)→A)→A

To compute x ∉ U(b) at N, return bottom at every label except c. At c on h return h q. Here q[B] f g l gives pair(x,g ⊥) at B = b and bottom elsewhere. If x is absent, q passes at Q(unequal) because g ⊥ belongs to the selected predicate. If x is present, choose a predicate containing it and take h calling its input at b with bottom, the constant function returning x, and bottom. This legal h obtains the rejected pair. Taking the fixed point after a graph f now gives a single w with J(w) iff f w is absent from U(b), **simultaneously at both carriers** and for all policies with the required c menu. This proves the union half of the strictness obstruction alone cannot distinguish the known examples.


### What raw graphs can already do

[Raw](../formal/FrontierResearch/MenuDiagonal/Raw.lean) and [Least](../formal/FrontierResearch/MenuDiagonal/Least.lean) check the self-application control above. Take any F with the distinguished variable occurring positively. The other free variables may have any fixed assignment σ. At any policy W put

    μ = intersection of all candidates X satisfying
        for all closed p passing F(X), C p belongs to X.

Here F(X) means interpretation with X assigned to the distinguished variable, and C is the same raw graph for all W and F. Monotonicity of F makes μ itself such a candidate. Hence C passes the constructor type when we interpret a new variable by μ. The equations hold at all closed graph arguments, irrespective of typing.

    D (C p)       = p
    R(i)[Y] g (C p) = g[i] id (R(i)[Y] g) p

Indeed A(i,g) receives itself and p, giving the actual recursive call λx.x A(i,g). In the second equation i is a chosen semantic label, available for all predicates. No finite type representing μ is supplied.

For D, restrict μ to the x with D x passing F(μ). This restriction contains bottom. It is closed under C since passage at F of the restriction implies passage at F(μ) and D recovers the input. Thus every x in μ satisfies this test. Similarly for R(i), fix a permitted result and a passing g. Restrict μ to the x such that R(i)[Y] g x passes Y. This contains bottom. For p passing F of this restriction, use the step at i with the restriction itself. Its inclusion is identity on graphs and the recursive argument passes by definition. The equation gives closure, proving passage at the whole recursor type. In the formal statement the two lifts above index zero keep parameters of F out of the new carrier and answer binders. For [body H](../research/claims/C100.md) the lifts are identities.

This is a control on semantic reasoning. The carrier is a predicate depending on the policy. No System F terms, type constructor representing that predicate, or derivation of the source conversion are obtained. In particular the unrestricted label i in the graph equation does not name an actual fixed point type. For i = O, the raw solution survives the choices used by the family diagonal, including the private inequality test.

**Next question.** Can one bound how a finite type recognizes predicates of graphs, accounting for arbitrary dependent choices at its inner quantifiers, in a way that separates the least predicate from every finite representation?

### Follow-up control proposed in review

Try to separate the specific raw least predicate from every finite closed type on closed graphs, in the same interpretation. Let z return greatest on the greatest argument only. Every type passes z because legal first arguments and structural codes omit ground. But C(p) always returns greatest on a particular non-greatest self-applicative argument. Check that z is missing from the least predicate. This would only compare predicates by equality. The source permits additional values.

[Gap](../formal/FrontierResearch/MenuDiagonal/Gap.lean) verifies this separation. Assume one legal label permits the bottom-only candidate. Following the result path with bottom arguments and this choice at every binder rejects greatest at every closed type. The graph z is the principal graph of [ground] → ground. Any closed input containing ground is greatest. Hence z returns bottom on every legal term argument, and also on every structural code. It passes every closed type.

Let v be the principal graph of [[ground] → ground] → ground. It lacks ground but contains [ground] → ground, so v v is greatest. Now z v is bottom while C(p) v = v v p is greatest for every closed p. The candidate consisting of bottom and every C(p) for closed p is closed under C, so μ is contained in it. Since z is nonempty and differs from each such C(p), it is absent from μ. This compares the particular least predicate by equality only. It does not prove μ is contained in every closed type, nor forbid enlarging μ or using a different encoding.
