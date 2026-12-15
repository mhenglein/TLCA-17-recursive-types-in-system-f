# Can nested mixed choices sustain the descent?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7724439096) · local 8077b8cc8255629cc85a04d1d87ba8ab8c019072, main 95fcb45.

## Route

Take [the two conditions](global-mixed.md#a-class-with-mixed-arguments) and remove the ban on nested mixed spines. In the symbolic calculation an immediate producer still stores a public telescope. Its domains can themselves contain mixed choices. Try to prove that repeated extraction of a proper domain with the resulting closed insertions terminates. First allow every closed insertion obtainable from an earlier choice anywhere in the type. Look for a cycle through an unrelated choice, including one passed as a bare variable. Then check which occurrences in a possible cycle have to be linked by real public calls. Test the examples from the preceding stages and the actual reader equations. Pivot after the exploration limit if a syntactic cycle persists.

## A cycle in an overestimate

The choice of the domain matters. Here is a cycle in a test that permits **any** positive proper domain and arbitrary earlier type choices. Write

    F(X) = ∀B.(X→B→B)→B
    G = ∀R.(∀X.F(X)→R)→R
    T(W) = F(W).

Start with W=G. At the leading B the one-step record type with the only available label is

    W′ = ∀R.(W→O→R)→R.

This uses level zero O at the recursive slot. Inside W under the original G, select F(X) and give X this W′. This is a positive proper domain and the step lands at T(W′). The old G remains a positive part of W′ two arrow inputs down. Repeating this operation keeps it available forever. All mixed spines here are positive and every positive use at a mixed binder inside the arguments is an immediate terminal. The test has ignored how X gets its value, and where the surviving input entered the computation. This is a cycle of **choices of shape** with successively larger types. There are no terms attached to it.

## A restriction on the first call

Keep the terminology of [the mixed test](global-mixed.md). Assume of a closed type T that

1. every binder mixed in the arguments occurs on a positive spine of T,
2. for each of them all its positive occurrences within the term domains of that spine are terminals of those domains.

There is no restriction on the number of mixed binders, including on a single path. I claim that, if Z(S) ≤ S for a fixed closed S, **Z(S) cannot split into any such T**. Use b:O throughout.

Take the symbolic presentation of the separate equation f z from a supposed split, with the changes of [the previous argument](global-mixed.md#moving-a-case-to-the-constructor). All surviving families belong to D by condition 1. In the E code start at the body under the leading binders of T. Its goal is the leading result A. This is a lexical variable, even when it actually stands for a large family. The only term variables here, apart from auxiliaries, are z and the leading variables k at the immediate domains K. There is no E case here. A neutral z or auxiliary head would survive before f. The leading variables are permanent on E. Thus the entire body is one call

    k · δ

with all occurrences of z in the term arguments of δ. The written terminal of K must be A or a variable β bound on K's own spine which is supplied A. No other leading variable is lexically equal to A. In particular it is immaterial whether two of them have the same actual assignment.

After finite replay consider this one application with the actual leading choices. D supplied them independently of z. Its leading answer choice is either Y or a family with an initial case on this answer. At a bare answer the application gives f z. In the case situation applying the pending eliminations to its result gives f z. The initial case must actually receive a constructed label. All terms representing the leading k and all pending eliminations are free of z. This includes the branch handlers of the initial case.

For generality we record two simplifications of the type choices in δ.

**Failed inference.** The intended inference was S ≤ V for the type V of one term argument of this call, just by separating the occurrences of z. That does not follow from the composite f z. Even u(z)=λg:S→Y.g z at V=(S→Y)→Y gives u(z) f=f z. This calculation extracts S at Y=S but gives no such extraction at Y=O. Also, f itself can be supplied by another leading variable used inside an argument. A first-call argument cannot strip f after abstracting the argument. We will use the [extraction at f](global-residual.md#extracting-the-domain) instead, and deal with arbitrary earlier calls. The simplifications in question need to work at all of them.

## Changing the inputs on the way to f

Consider an ordinary System F term of type Y convertible to f z. Here Y is a variable, f:S→Y, z:S, and S closed. Mark selected **occurrences of type abstractions** in the original code. For each marked ΛX record a result prefix of its type, from X to the terminal variable of its written spine. The hypotheses on X are as follows.

* If X is not the terminal, it has at most one sign in the term domains.
* If X is the terminal, it still has at most one sign in the term domains.

It suffices to mark occurrences with either property. Count signs at the domains. Earlier substitutions preserve the occurrences at X on this prefix by capture avoidance. A variable at the end may become a compound, in which case stop at the old end and retain any remaining eliminations as a tail.

**Claim.** One can expose f J with J=βη z in a modified head calculation in which every marked abstraction entered on the way to f receives O or Y. The changes are made to individual applications as they are encountered. The argument of the literal occurrence of f that is reached is still its own original syntax with assignments made to its enclosing binders. Here require each original occurrence of f to have its argument in the syntax. Retain environments on copying, including under a pending list. The new calculation only needs to produce an equation on open terms, not to define separate programs for the whole split.

### Changing one application

At a marked head redex let W be the actual operand and τ the pending tail after the recorded prefix. There are enough eliminations for the prefix since the goal is the rigid Y. Retag just this occurrence at a fresh type P. Keep the other type operands and use the original actual term operands, with structural transport on each term domain. At a positive occurrence use u:W→P and at a negative one v:P→W. Under an arrow reverse direction in its input. Only one direction is needed, or neither. The other actual type operands do not mention P. At P=W and the map identity one gets the old application up to wrappers and structural η expansions.

We use this observation about any resulting expression at Y which specializes at the identity to f z. It already gives f z up to βη with the map free. In the β-normal form specialization followed by reducing the identity wrappers preserves all type applications. A saturated u gives an atomic P and has no further eliminations. At v the argument at P is neutral with an ordinary head, there being no u. Here W has no P, so v itself cannot yield P except by further applications, in which case peel v recursively on its first argument. After specializing this leaves a neutral even under the remaining eliminations. A bare map becomes an unapplied abstraction. These assertions follow by induction on subterms. No application involving free P can disappear on η shortening either. Its operand becomes a compound or a free variable, never the locally bound variable of such an η step. The short answer f z has no type application. Thus the changed β-normal form has no type operand involving P.

From the P-free goal follow types through this form. At introductions and ordinary heads the types remain P-free. A u head or bare v cannot give such a goal. An applied v would need an argument of type P, again impossible by peeling. This proves the observation, including for W=Y.

If X is not the terminal, keep τ. The whole result specializes as required, so by this observation take P=O and use a constant map from b. If X is the terminal, consider the prefix **before** τ at P. An ordinary normal head would survive specialization and the further eliminations, so would have to be f, impossible at P. With only v, peel as above to the same impossibility. Consequently there has to be a positive use and the head must be u, say with argument w. One can expose that head without reducing within w. Now w · τ specializes to f z. By the observation it already gives f z. Choose P=Y and u=λa:W.a · τ. Drop τ from the outside of the prefix. Its new value gives exactly the required result. All changes use typed applications and abstractions. In particular the original W need not have an inverse into Y.

### Why the successive changes terminate

Use the number of marked type abstractions consumed on the ordinary weak-head path to f as a measure, recomputed on the current term. Make the change just at the marked head, taking the new type β step. All newly written map and transport binders are unmarked. Keep original marks on copied terms.

At a nonterminal change the head path with P and the map free reaches f. Hence it has the same marked steps on substituting either the identity or the chosen constant. No step before f can have the free map as its head. At a terminal change split the path at the head u. Up to that head the substitutions again preserve the steps. With identity and the outside τ the next calculation is w · τ at the identity. With the new u and no outside τ it is w · τ at the new substitution. Its head with the map free is f. So here too the two paths have identical marked counts. This comparison includes all steps in copies of the old tail which are actually used.

For clarity, in comparing the identity specialization with the old calculation one can run both machines with fully pending eliminations at the rigid result Y. On entry to a transported term an unmarked wrapper for a universal consumes and passes on the same type argument. A wrapper for an arrow consumes and passes on the argument with the reverse wrapper on it. Continue with the result wrapper. At an identity leaf the wrapper is removed by one unmarked step. Thus each time an old introduction is entered it receives the same type or a correspondingly wrapped term with its original environment. Variable lookup keeps that correspondence. This proves by following the old path that structural expansion changes no old marked count. There is no stop under an unsupplied introduction at Y.

The marked head step being changed is therefore lost and the remaining count is unchanged. Between changes ordinary head normalization terminates. The equation at the end follows on comparing arguments of the neutral f. In this calculation we never reduce inside an argument before it is used. A tail put into a map can include a copy of an old application of f, with its assignments. None of the new code introduces f or breaks up its original syntactic application.

## A relation on closed types

For the two hypotheses of this note, the following overestimate of the next target suffices. Give every binder a set of allowed closed fillings. Process spines from the root down. Nonmixed binders have the sole filling O. On a spine with mixed binders Xᵢ, construct their sets simultaneously.

* Begin with O at each i. At each finite stage retain the preceding possibilities. Also permit at i a Church sum with answer R, using any subset of the immediate term domains K on this spine whose terminal is Xᵢ. A handler has the telescope of K ending now in R. The empty sum can be O.
* In these telescopes keep local variables bound. Fill occurrences of variables of the current spine by choices from the preceding stage, and variables from higher spines by their already allowed fillings. Choices can be made independently at different occurrences. Use the union of the finite stages.

A step selects **any positive proper domain V** in the written closed type and gives each free occurrence in it an allowed filling. No step is made just for having a slot. In particular O has no step. In the shape cycle above, the X of G can now receive only O.

### Termination of this relation

Call a closed type good if it admits no infinite sequence of steps. A type is good if all its immediate successors are good. O is good. Here is a stronger statement useful because the sums have arbitrary finite depth.

> Let U have the two hypotheses, with signs read from its root. Suppose every free occurrence is positive. Replace free occurrences, independently, by good closed types having the same two hypotheses. Then the result is good and has the two hypotheses.

The hypotheses are preserved by positive closed substitution. At a join of spines the old binders have no occurrences in the new domains, and vice versa. Any old terminal required by condition 2 was bound and is unchanged. New mixed spines have positive sign. Closed O at positions of either sign is harmless as it has no domains and no mixed binder.

Induct on the number of arrows in U. With no arrows there are no domains except in a possible inserted closed type. The prefix has no effect on choices inside it. More generally, throughout this proof a closed insertion has the **same** sets of fillings for its binders as it had by itself. At a joined spine its domains cannot end in a prefix binder, nor can a prefix domain end in an inserted binder. The stage construction therefore does not mix the two parts. Below the joined spine the same assertion follows by induction down the type, since the inserted part has no free occurrence from outside it.

For the induction step first show that every allowed filling for a mixed binder of the original U is itself good and has the two hypotheses. Work in the filled type, in order of spine depth, and on each spine by simultaneous induction on the stage. The O case is immediate. For a new sum consider each K giving a handler. Its own spine is negative in U so it has no mixed binder. At the sum this remains the case, as its telescope ends in R and the insertions are closed. The new R is nonmixed.

The term domains V of these handlers were positive domains two inputs below the creating spine. Within V, any occurrence from a higher mixed binder X is positive. In fact its spine was positive too. A negative occurrence there would be a positive use from the immediate domain of X, deeper than its terminal. This violates condition 2. The original free slots of U in V have positive sign as well. The remaining exterior binders have O as filling. Thus V with the indicated insertions has the hypotheses. In any step out of the sum the handler locals are filled with O, since they are nonmixed. With this last substitution, each such V is good by the induction on arrows. To apply it, first put O at any nonmixed open positions, including negative ones, and take the other positions as independent positive holes. This has fewer arrows than U, since O adds none. The closed fillings at these holes are good by assumption or the earlier depth and stage inductions.

Every step out of the sum either selects such a filled V or selects a positive proper domain inside one. In the latter case it is also a step from the corresponding filled V. Indeed the only extra enclosing binders are the handler locals, the answer R and possibly vacuous binders. Their relevant occurrences have just the fixed O choice. Filling earlier at O gives the same internal choices, by the stage definition and absence of capture. Thus all these successors are good. This proves the assertion for the new sum.

Finally take a step from the original filled U. If the selected domain is strictly inside an inserted closed type, use its goodness and the independence of the sets just proved. Otherwise it comes from a written positive proper domain of U, possibly just an open slot. Fill nonmixed positions with O first. By the same sign argument all remaining free occurrences are positive. Each filling is good by assumption or by the preceding proof for the sums. The induction on arrows now applies. This proves the stronger statement, in particular termination for closed T. Independent review of the immediate-domain version suggested the arrow count and treating vacuous and one-signed slots before induction.

## Why one step is available

Work in the ordinary finite implementation of the symbolic calculation. Its type families are on D only. Omission of caller variables still holds at nested mixed spines. In a kept field of an immediate argument there can now be an older literal from an enclosing declaration. Its original references are available in the caller context, which was fully retained while doing the symbolic substitution. Use [the original references](global-mixed.md#omitting-what-the-caller-already-knows) for the whole prefix, including those of older occurrences in the head declaration. The fields left at each constructor are just the immediate argument's telescope.

Mark two kinds of type abstractions in the implemented D code.

* Mark those introducing type slots on negative public spines.
* In handlers of the record implementations at D case sites, mark the type binders of the stored telescope. These too come from negative public spines. The case goal replacing the terminal is independent of these binders.

All are one-signed in the term domains by condition 1. Previously supplied types cannot capture these binders. No marks are needed inside level maps or other closed auxiliary operations. Implement branch bodies using explicit let bindings for the raised fields at their full level before executing the body.

Use the changed path to the first f. Its argument J has D syntax in its original lexical context, with actual assignments. Neither the type changes nor the moved tails put a new free reference to z in that syntax. An application inside a moved tail retains its own argument and assignments. An ordinary occurrence inside arguments of a free f or z cannot be entered on this path since the enclosing head would already have stopped it. Thus no binder inside an external answer can surround this first f. All nonpermanent lexical type variables at J are from the marked binders. Their assignments are Y or O.

The term variables at J apart from permanent assumptions are positive proper public domains with the substitutions of the generated code. This includes variables for raised fields. Retain the let assignments and stop at a reference to the raised field, without including its defining expression in the text of J. All branch references to tuple terms use these bindings or recovered caller references. No raw handler of a Church elimination or extra variable internal to a level change has to be abstracted in J. Apply [separation at f](global-residual.md#extracting-the-domain) on this modified path. Specialize Y=O, default f within the argument equation, separate the occurrences of z **by lexical term assignment**, and abstract the assignment giving the surviving name. This yields S ≤ V[W] for one such variable.

After specialization all bare assignments are O. Every other slot of V is filled by a literal family with parameters now O, including all fixed D parameters. Trace each literal to its lexical public origin. A head declaration keeps its old origins, including when received through a case. A new compound choice comes from the slot just opened. A literal in a field of a retained signature was inherited from the head declaration or chosen on this same prefix.

Induct on implementation level. At zero the allowed filling O suffices. At a positive level the family is precisely a sum of telescopes for its written slot, with one possible label at each immediate producer. There is at most one site per such argument because the constructor occurs immediately after its introductions. Earlier occurrences are given O or families at the preceding level, at the corresponding original binders. The local types of the telescope remain bound. In fact any parameter needed by a literal in these immediate declarations was available in the creating head prefix before entry to this argument. Thus it cannot be a new local type of the telescope. The resulting sum is allowed at the slot. This proves the assertion also for the full-level assignments at J.

Therefore the new closed type is one step from T. Composing S ≤ V[W] with the same fixed Z(S) ≤ S gives Z(S) ≤ V[W]. Iteration contradicts termination. This proves the asserted exclusion under conditions 1 and 2. Independent review checked the marked count and the extraction, emphasizing the let bindings. The actual argument **terms** may still contain arbitrary old types through a copied tail. Only the types of the declarations have been bounded.

### A simpler termination proof from review

The relation itself terminates more generally. Keep the definition of allowed fillings using only binders mixed **in the arguments**. Drop both structural hypotheses, permit a step to **any proper domain**, and in the induction permit arbitrary closed good substitutions at all free occurrences. Use maximum depth in the tree of arrow domains as measure. For a new sum the handler K with its terminal changed to R, on putting O for R, is a smaller original K with one free occurrence filled at O. That terminal occurrence was free in K. The other exterior occurrences have good fillings by the same inductions on depth and stage. Hence this whole modified K is good. A step from the sum selects it or makes a step inside it. R is nonmixed and the fixed O insertion preserves the other internal filling sets. The argument on closed insertions at joined spines uses no sign restriction. This proves the stronger termination statement. Extending the **availability** of a step is a separate problem.

## Checks

In the cycle example a genuine smaller split is possible. With I=∀X.X→X encode z:I in G by packing O with the value

    ΛB.λl:O→B→B.z[B] (l b (b[B])).

Decode the package at I with handler ΛX.λu:F(X).ΛB.λy:B.u[B] (λx:X.λv:B.y). This gives z on a variable. Thus E p[B] k = p[B] (λz.k (encode z) (b[B])) and the list Y, λv:G.λw:Y.f (decode v) recover p[Y] f. This is Z(I) ≤ F(G) in the auxiliary context. The argument does not presume Z(I) ≤ I.

On 8077b8c plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/nesting.py` (SHA-256 `dc4d9c196628dda8c05dbcbaa86c5769d9c6f414c213b9c34f62eff953ce6308`) passed 16 checks with 271 cached contractions. The 20,000 contraction limit did not intervene. These include the smaller split, failure on dropping its hidden value, the original and moved tail in a two-step marked calculation, a nonterminal at bare and compound operands, a mixed transfer which fails at constant maps, and Joint and Binary at their reader equations. A separate head counter with limit 200 found the expected counts 2, 1, 0. Eight instances of the permissive cycle passed the shape checks. Two independent tests for the present class agreed on 173,442 closed types through twelve nodes. There were 164,455 satisfying the conditions here, including 15 outside the preceding mixed class.

This is an ordinary proof with finite controls. The original question is **open**. At a negative mixed spine E can still pass a variable carrying a completely unrelated earlier choice and both directions may be needed. Can the executions before f be separated from the later requests so that even bare transfers have to account for their actual position?
