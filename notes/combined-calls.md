# Combining whole child calls at several types

14 December 2026 · 17-AV · [Issue 87](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/87) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/aed6885ae65cba302836cd6b68480d6368b29bf8)

**Theorem.** Let P X = ∀Z.Z→X. In the [fixed constructor](all-predicates.md#setting) replace the entire expression a (n[D] m) by any expression e defined below. Write Cₑ for this constructor on N. For every closed System F term R of the required recursor type the open equation fails.

    R[Y] s (Cₑ p) ≠βη s[N] id (R[Y] s) p.

This includes requests with arbitrarily many child calls at different types. The [two-call example](#two-calls-under-one-operation) still recovers its input and supports iteration. [Lean theorem](../formal/FrontierResearch/CombinedCalls/Admission.lean)

**Idea.** Test the child at a positive tag greater than both earlier tags. A call can trigger the test at D or at Z. One observation suffices at either type, even when both carry exactly the same tag. The other calls miss. We can then type the rest of the expression without assuming that the tested child is a legitimate input.

## Terms

Keep the joint reader, the direct call n[A] h and the surrounding term. The request now has body e in

    ΓD = l':L D, b:A→D, a:D→A, z:Z, n:N, k:K B, l:L B,
         g:A→B, f:B→A, h:H A, p:P N.

The four type variables are A,B,Z,D. The [type definitions](all-predicates.md#setting) and the type of R are unchanged. [Family](../formal/FrontierResearch/CombinedCalls/Family.lean) checks that Cₑ : P N→N is closed.

Before reduction, build an expression from typed leaves by term application. An outside leaf omits the free child n and does not apply a term to the literal type argument N, even under a binder. A call leaf has the form n[E] u for any type E formed over the original A,B,Z,D and arbitrary typed u:H E. The restrictions on outside leaves do not apply within u. No new binder surrounds a call leaf in this grammar. New binders inside u are allowed. Use any resulting expression of type A for the request.

[Expression](../formal/FrontierResearch/CombinedCalls/Expression.lean) defines this grammar as `Expr`. It checks the original case, zero calls, a repeated D call, two calls at different types and an arrow instance. The grammar is on the source tree. It does not require a normal form.

## Two calls under one operation

Consider

    combine = λx:D.λy:Z. a (l' (ΛT.λ_:T.x) (λ_:K D.b ((p[Z] y)[A] h)))
    atD = n[D] (λ_:Q D.b ((p[Z] z)[A] h))
    atZ = n[Z] (λ_:Q Z.z)
    body = combine atD atZ.

Here p[Z] y : N. Contracting the two outer applications puts atD under the new type and term binders of the first argument of l'. It puts atZ inside the second argument. Both subterms survive. [Control](../formal/FrontierResearch/CombinedCalls/Control.lean) proves conversion to this expansion, and checks the original open recovery and iteration equations. It also checks an inhabitant of the full recursor type. Those equations do not imply that the two subterms are both evaluated.

## Proof

We use the [lower and upper graph tests](all-predicates.md#proof-of-necessity) with the family R₀(X) = X. We need their substitution and typing lemmas, not the single-request conclusion. Fix v, the upper graph value of Cₑ on two bottom inputs, before testing v. Graph evaluation never consults the predicates.

### One test for all calls

In the upper test of N, suppose the earlier type choices A,B have tags i,j respectively. The column of A agrees with its ordinary predicate at every row (k,X) with k ≥ M, for some M independent of X. At the application of k[N] in the field let

    r = M+i+j,   chosen tag = r+2,   selected row = (r+1, All).

Here All contains every graph value. Choose the named target T to be an arrow from the tree variable to itself. The desired reader W(q) = q[1] id id ⊥ passes H at every predicate. Use the [trial probe](paired-probes.md#record-the-two-replies) for tag r+2, marker mark(T,0) and W. Thus a call on the probe returns bottom unless the tag and marker both match. On a match with lower handler w, it returns pair(W,w). The permitted upper predicate contains this pair whenever w differs from W.

Use structural type N, tag zero, ordinary lower N and upper predicate consisting of bottom and this one probe. The column at this instance equals lower N except at rows (0,X), where it is {⊥}. This is permitted by the probe alternative. The lower view passes N→B by ordinary typing in every row. In a row with domain {⊥} restrict this test to bottom, which belongs to lower N. All rows share the same lower child argument, so n = ⊥. The upper child can be bottom or the probe. In either case keep that value unchanged through **all** calls. The original input p is bottom in both interpretations.

The later choices of Z,z,D,a,b,l' can now be arbitrary passing choices. The [context invariant](../formal/FrontierResearch/CombinedCalls/Context.lean) retains all ordinary lower memberships and every row, as well as upper membership at every term slot except n. It follows by extension. A type binder weakens existing entries in all assignments. At each term binder choose the lower and upper inputs given by its arrow test. At n we still have closure of the upper input. We never require it to pass N.

Consider **any** typed call n[E] u. We prove its upper membership at E. The lower argument of the call is the graph value of u in this same lower environment. Its upper value is closed by closure of graph evaluation, even if u uses n. The [call calculation](../formal/FrontierResearch/CombinedCalls/Calls.lean) is as follows.

1. If the upper child is bottom, the result is bottom. If E is compound, its tag is zero. At A and B the earlier tags are smaller than r+2. All these cases give bottom.
2. At a hit at either D or Z the marker determines the named predicate of that variable, namely T. Its column at the selected row equals All. Indeed the tag is positive, so the policy fixes its column, and the marker is injective on descriptions. To finish it suffices to prove that the lower u differs from W.
3. At D the map a in the selected row sends **every closed input** into the original predicate of A. The domain is All and r+1 ≥ M. With p and n bottom the [single-reader inequality](../formal/FrontierResearch/AllPredicates/Single.lean) applies to u:H D. Its only tag restriction is that D avoid 1.
4. At Z use [singleZ](../formal/FrontierResearch/CombinedCalls/Later.lean). In the two tests of the [signal argument](all-predicates.md#why-a-copy-is-impossible) change the ordinary predicate of Z to All and retain T for its extra test. Every other variable retains its ordinary predicate in both tests. Only z has a type mentioning Z. The original z passes both. The ordinary input premises suffice at a,b,l',f,g,h,l because their result variables are unchanged. At k use the same intersection argument for K B. Both p and n are bottom. Thus u:H Z passes the extra test. The tag r+2 of Z differs from 1. The signal package at 1 now distinguishes u from W exactly as in the D case. There is no condition on the tag of D in this argument.

These are two implications about the same primary environment. They do not change the program or require D and Z to have distinct tags. This proves the required membership for every whole call with the one probe selected before Z or D was supplied.

### From calls to the open equation

[Outside](../formal/FrontierResearch/CombinedCalls/Outside.lean) proves the upper test for each outside leaf given all upper slots except n, the primary lower test and all rows, and the stated assignments. Carry the missing slot through term binders. At a type application reuse the stored choices for a variable. A compound has tag zero and, by rigidity, its structural instance cannot be N unless it was literally N. Thus the proof need not already know that the constructor output passes at N.

At term abstraction track the shifted index of n. At type abstraction extend the assignments by the permitted choice and weaken the old memberships. The upper test for an outside leaf is thereby independent of any assumption that the upper child passes N.

Induct on the [expression](../formal/FrontierResearch/CombinedCalls/Expression.lean). Both kinds of leaf just passed. At each term application the lower argument passes the primary test and all rows by ordinary System F typing of the **whole** argument. The upper argument passes by induction. Apply the upper arrow clause to this pair. This proves passage of e at A.

Now follow the [actual view](../formal/FrontierResearch/CombinedCalls/View.lean) up the term. The indirect request passes Q A since its choices were arbitrary. Applying h then g gives a B. The direct request at A misses and g again returns a B on the passing pair. The earlier l therefore gives a B on these two fields. At k[N] this supplies the view required at the chosen instance. The second argument p passes everywhere by bottom. The separate joint reader returns bottom. Applying the outer l, f and h in order gives the result required by the test of v. At each such application the lower argument passes in all rows by its actual typing.

Only **now** does [permission at every compound](../formal/FrontierResearch/AllPredicates/Policy.lean) follow. As in the [recorded step](bottom-child.md#the-open-equation), take the answer predicate omitting the record of N, the identity, the actual recursive call and bottom. The identity would force the selected upper domain into upper N on closed values. The trial alternative is impossible because every admitted trial has a closed probe failing upper N on its own reader. The other alternative contains v and gives the canonical lower predicates. The alleged equation would therefore make the supplied recursive call return the omitted record on passing inputs. This verifies the step test by contradiction. Applying the typed R to that passing step and the constructor input yields the same omitted record, a contradiction. This is [Family.exclusion](../formal/FrontierResearch/CombinedCalls/Admission.lean), using only soundness of conversion in the model.

## Limit

An arbitrary outside term can instantiate a universal at N itself. Before v passes this can require precisely the permission still to be proved. The argument also leaves unrestricted calls under new binders outside the grammar, changes to other fields and other constructors or representations open.
