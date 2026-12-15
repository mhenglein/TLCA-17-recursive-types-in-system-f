# One surviving term at the public arguments

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7722474471) · local df1215dfe75ebc91e0c49c7e5e78bd926243d127, main 10c5306.

## Route

The [menu test](global-menu-game.md) recognizes an entire predicate at public arguments. It does not say that the input itself was transmitted through the argument which read the menu. Follow a single open term in the [two-view calculation](global-interfaces.md#what-gets-tested). Try to extract a retraction into a **single** public argument, first with all actual types, then removing private types. A strict loss at the repeated argument would give a route from the slot to arbitrary representations.

Check first whether a term may go through a bare variable while a separate callback forwards the fresh type. Can we move the term into that callback? Test a conversion requiring a later argument, type arguments local to the application, a dependence on several hidden types and a private exchange in both directions. Stop or pivot on the exploration limit if an occurrence bound still does not give a loss at the whole type.

## A sequence of retractions

Use any split Z(S) ≤ T as in the game, and take S=T for the recursion problem. In calculation 3 the answer at z:S has a list τ recovering the fresh slots Σ. Take a term entry x:U of Σ and the corresponding expression t of τ, so t=βη x. Keep the variables of the type slots of Σ free. Other free terms and the other term slots may eventually be supplied from b:O.

**Ordinary result.** Take the final arguments with their head substitutions unfolded, before doing any reductions *inside* the arguments. There is a sequence of public term supplies from the binding of x to t, beginning and ending with D supplying E and alternating directions. At **every** such supply, if its public domain with the actual type substitutions is V, then U ≤ V in this context. One may take the map both ways to use its input just once in syntax, prior to normalization. The actual domains can involve arbitrarily large private operands.

Separate all free occurrences of x in t by fresh names. Identifying them does not create a redex in a βη-normal form, so exactly one name survives, as the entire normal form. Keep this occurrence and use defaults at the others. Trace its path out through the unfolded term substitutions, without reducing the intermediate arguments. Each term inserted for a variable on that path occurs as a whole subterm. The head computation made no reductions inside the final t. At each such insertion, its supplied expression after unfolding earlier bindings is independent of binders at the place of insertion, by capture avoidance. In particular it can be abstracted as a single argument even under later λ and Λ. It has the type of that input at the earlier actual assignments. The inner term with the distinguished x gives the encoding into that type, and t with a fresh variable at that one subterm gives the decoding. The composite is the separated expression, convertible to x.

At crossings of sides the binding must be a public arrow. Its position has its original public domain before substitution. The binding of x was on D, the syntax of the final argument is on E. Thus there is at least one such crossing, and deletion of the private steps gives the claimed alternation. This proof addresses term arguments. Tracking only the origin of a type argument cannot identify these retractions.

## A list with just the incoming public arguments

There is a more useful way to retain the **outermost** crossing on each path in t. In the game proof, verify E's side. Use the version fixing every public transfer of a bare fresh type to that type. At all other incoming type transfers from D in calculation 3 use distinct new type variables P, one per opening. Write W for the tuple of actual type operands after specializing the earlier environments. Thus the W are expressions in the fixed context including the fresh type slots, independent of the new P. Use actual types and terms at the start of calculation 3. They are independent of the fresh inputs.

Unfold private term bindings of E in t. At each incoming public term binding from D stop, writing a variable hᵢ instead. Use the public domain Fᵢ in E's view. This means earlier leading choices already specialized, D choices replaced as above, and E's own type applications using the written operands under these replacements. The resulting t is an expression c(P,h):U. It has no x. The field types Fᵢ(P) can include **E** operands. For the actual incoming terms aᵢ(x) we have

    aᵢ(x) : Fᵢ(W)                 c(W,a(x)) =βη x.                 (1)

Only the remaining variables in the fixed context are suppressed. In particular at this point the aᵢ may include earlier E closures with their full environments.

For clarity, the [matching argument](global-interfaces.md#why-the-private-contractions-are-safe) works here with types in place of predicates. On an E private tree retain the assignment of its forming syntax by types with the new parameters P. On a public tree use the written type for every E supply and the specified parameter or fresh slot for every D supply. A bare operand at the actual image of a fresh slot keeps that slot, by induction. An E private arrow matched on the two sides of a private term binding therefore has identical domain types in these assignments. Passage of the tree through variables with different outer names does not rename its interior. At an incoming public argument no agreement on a private tree of D is needed, since the variable stands for the whole value. Term substitution within E is thus typed. Every assignment specializes back by P=W. The final arguments at z have exactly the prescribed slot types since each final type operand is the right bare slot. This proves (1). One can duplicate a variable hᵢ per use or keep just one per incoming binding.

## Moving the input to an observer

In (1), call fields returning a P variable producers. Write their types Kₛ(P)=∏Δₛ(P).Pⱼ. The telescope can interleave ordinary and type arguments. Call the other fields observers Dₗ(P). Their final variable can be local or in the fixed context. Rename the actual fields hₛ(x), aₗ(x) respectively. In particular an entire input at bare P is a producer with empty telescope.

**Finite change of interface.** There are n and a subset J of the P indices such that for at least one observer l there is an open retraction

    U ≤ Dₗ(Lₙ).                                                   (2)

L is a simultaneous list. With no private returns (J empty) it starts at O and each successor at j consists of the sum of tuples Δₛ(Lᵢ) for the producers returning j. With returns, add a Wⱼ branch at j in J, also using Wⱼ at level zero there. These are the [finite mixed layers](global-unfolding.md#arbitrary-carriers-with-values-arriving-in-the-other-direction) with W at the leaves. If the only positive occurrences of P variables in the fields are the final results of producers, J is empty. The latter case removes **all** the W, even those depending on fresh type variables and even when the original field containing x was a bare P. The Fᵢ can still contain E operands.

To prove this, in c give the producer variables fresh kₛ:Kₛ(P), the observers their actual terms transported from W to P with u:W→P, v:P→W. Use the two oriented rules

    vⱼ (kₛ · δ) → hₛ(x) · Δₛ(v,u) δ              vⱼ (uⱼ w) → w.

They terminate together with β by [direct simulation](global-unfolding.md#arbitrary-carriers-with-values-arriving-in-the-other-direction). Specialize P=W and u,v to identities and use literal maps on the lists in the abstraction supplied for k. Specialization of the expression gives x up to βη by (1).

In a joint normal form no P,k,u,v survives. Indeed start at the P-free expected type U and traverse as in [the original proof](global-unfolding.md#why-the-symbolic-calculation-reaches-the-actual-answer). A neutral k or u cannot have P-free type. At an applied v its neutral argument at P can only lead, after peeling, to an ordinary head with a type argument mentioning P. This survives specialization at a compound type or with a free type variable, and cannot be removed by η shortening. The same applies at every ordinary neutral reached by the traversal. The target x has no type argument. The normal form therefore gives x by ordinary βη. Here the W can use the free variables of Σ, but none of the bound variables in the term being traversed.

Record exactly the indices used in the second rule in J. Use n at least the number of steps of the first rule. The [replay](global-unfolding.md#mixed-replay) gives

    c(Lₙ,kⁿ,D(Uₙ,Vₙ) a(x)) =βη x,

where kⁿ constructs and lowers the tuples, Uₙ inserts a leaf or supplies a default, and Vₙ evaluates constructors using the hₛ(x). The finite calculation is unchanged by its result now being U instead of a final observation on a folded value. Initially the v in the observer transports have full budget. The first rule loses one unit and the second rule uses a leaf at any budget. When P occurs only negatively in the observer types and the Δ inputs are positive, no u is ever introduced.

Only the transported observers can contain x in the replay. This is why (2) concerns them even if the original input occurred solely in hₛ. Give the copies of x in different observers different names, retain the surviving one and replace the others from b. Abstract the corresponding observer as a single input of c. This gives (2) and also proves that at least one observer was needed.

### Predicate cost without counting the Church packaging

Suppose J is empty. Independently of n, both absolute depths of U (with other free variables fixed to the programmable predicates in the lower test) are bounded by the maximum of both depths of the selected Dₗ and all producer domains Kₛ, computed **before** replacing P. This also bounds both relative depths at any free X. One may use the relative test alone here: a relative depth k in U cannot exceed that same maximum. Producers unreachable by following P occurrences from Dₗ to their producers and then through their input fields can be omitted.

Use the [record predicates](global-unfolding.md#a-strict-loss-at-the-leading-choices) Rᵢ at the layer tags instead of testing general members of Church sums. In the mixed case with J empty the backward maps used in the level changes and the Uᵢ are constantly bottom, so the same induction gives passage of kⁿ and Vₙ for these predicates. The latter uses passage of x. The graph of x is otherwise arbitrary. The modified observers with the other copies of x set to bottom pass unconditionally, using their own evaluation maps. Therefore the test of the selected transported observer under Rₙ is equivalent to passage of x. In the reverse direction apply the typing of c at the Rₙ assignments and the replay equality even on failing x.

Each record branch costs the negative of a producer test, with a first-order equality at the result. Insertion of a preceding R can reverse sign but has no free predicate variable from a surrounding branch or field. Keep the original free variables fixed throughout all branches. The [section argument](global-dependence.md#upper-bound) gives the asserted maximum. For the absolute lower test at an open type give the free variables fixed programmable candidates, using the same tables at external results as in the [relative calculation](global-relative.md#a-lower-bound-against-an-oracle-chosen-later) but without the oracle row or an attachment requirement. For the relative version supply the oracle row as there. Thus the many universal binders introduced by the Church representation of the records cannot account for a missing run.

A limited improvement when there are returns was suggested in review. Suppose at an index j every second-rule step at residual budget i returns the same fixed-context term wᵢ,ⱼ(x), up to conversion. Require it independent of local binders and symbolic maps. Take n strictly larger than the first-rule count, fixing the residual budgets for this calculation. Replace the Wⱼ branch by a nullary leaf. Use a constant map into the leaf for Uₙ, preserve the leaf in both level changes, and let Vᵢ return wᵢ,ⱼ(x) there, using defaults at unused indices. The first-rule calculation uses the same reverse compatibility and the second rule now needs equality only at the indicated returns. No leaf is used at level zero. Thus this branch needs only a constant record. This is a syntactic replay assertion. In a predicate bound one must also justify passage of the chosen wᵢ,ⱼ for passing x, for example by fixed-context typing.

## Detours on open programs

Here are two tests before considering mixed fields. In both use U(X)=Z(X), S=∀X.U(X)→X, and public target Z(J). Take

    K(C,B) = ∀Y.(C→Y)→B→Y.

For J=∀X.∀B.B→K(X,B)→X let the encoder give p[A] the function sending z to

    g (ΛX B.λv k.z[X] (ΛY.λl.k[Y] l v))

at result A with g:J→A. The decoder supplies at the desired answer the argument

    λj:J. f (ΛX.λx. j[X][U(X)] x (ΛY.λl v.v[Y] l)).

This gives p at the desired answer and f. The term x in the argument to z crosses at a **bare B**. The request at fresh Y goes through a different term argument K. There is no common public universal in the field carrying x. Moving x to the separate observer works here, using a fixed value at B and an observer returning x[Y] l.

For a stronger test from independent review let

    W(X,C) = ∀B.((X→C)→B)→K(C,B)→X
    R(X)   = ∀C.W(X,C)→X
    J      = ∀X.R(X)→X.

The function supplied to p now sends z to

    g (ΛX.λr. r[X] (ΛB.λm k. z[X] (ΛY.λl.k[Y] l (m id_X)))).

For g the decoder supplies the function on j returning

    f (ΛX.λx. j[X] (ΛC.λw. w[U(C)] m k))
    m u       = ΛY.λl. x[Y] (λs:X.l(u s))
    k[Y] l v  = v[Y] l.

Again the answer is exact on p and f. Before C is identified with X, the function u:X→C is necessary in this implementation. In particular keep the displayed surrounding programs, replace m by the constant default b[U(C)], and try a different k in the context of independent X,C with x:U(X), allowing the other variables there as well. At the call with the default, k must then produce x[Y] l after specializing C=X. With w neutral this would already require x[Y] l before specialization. Identifying two free type variables creates no redex in a βη-normal form, and this application is ill typed at l:C→Y. If w is used, each full use of the actual w exposes the neutral z with a surviving application. More explicitly, first substitute the actual j containing z. It does not depend on the fresh C. Normalize the proposed expression k[Y] l b[U(C)] with w still a variable. Its Y-valued head is saturated if it is w, and in that case substituting the actual w exposes z. Such a w is impossible also on the path to the required head l in the argument to x, including in its η expansion. An argument of l at X would have to be its fresh bound input at C, for which a w head again cannot work. Other neutral heads stay neutral. Thus w cannot supply the missing conversion. This concerns the indicated fixed surrounding code and default.

The successful replacement changes B to X→C and uses

    m = id_(X→C)            k[Y] l u = x[Y] (λs:X.l(u s)).

It stores the pending argument and moves x into the observer. This is the one-producer version of (2) using the field itself in place of a one-field tuple. It works already with C abstract.

## Arbitrarily costly private types in a mixed case

In the preceding observer result one cannot eliminate the W branches in general while keeping only tuples of the **exposed** producers. This fails even if both sides of the resulting list retraction can be redesigned.

For each k≥2 choose G(D) with r⁺_D(G(D))=k, for instance

    L₀(I)     = ∀V.V→I
    Lₙ₊₁(I)   = ∀V.(V→I)→Lₙ(V)→I
    G(D)      = ∀A.(∀I.(I→D)→(I→A)→Lₖ₋₂(I)→A)→A.

The k successive groups from A through I and the k−2 later linked choices alternate signs and are reached from D. The final reader binder has no incoming edge. Put

    U(X,Y) = G(X)→G(Y)
    S      = ∀X Y.U(X,Y)→Y
    J      = ∀X Y P.Z(G(X)→P)→(P→G(Y))→Y.

Use public target Z(J). The encoder sends p at A,g to p[A] applied to the function on z returning

    g (ΛX Y P.λm k. z[X][Y] (m[U(X,Y)] (λu:G(X)→P.λd:G(X).k(u d)))).

Use for g the function on j returning

    f (ΛX Y.λx. j[X][Y][W] (pure a) c),

where pure a=ΛB.λl.l a and one can take either

    W=G(X),   a=id,   c=x                 or
    W=G(Y),   a=x,    c=id.

Both give the required open answer. In (1) the fields for the actual list on the way to z are Z(G(X)→P) and P→G(Y), with no exposed producer returning P. A producer G(X)→P occurs inside the first field.

**Lower bound for this interface.** For any W, if U(X,Y) retracts through the two fields

    Z(G(X)→W)            W→G(Y),

then r⁺_X(W)≥k or r⁺_Y(W)≥k. Allow extra fixed parameters and b. Indeed separate the copies of x in the two supplied fields. The free identity selects just one field by the name argument for (2). Every open retraction preserves both relative depth inequalities at a fixed free variable, by applying [upper and lower bounds with an oracle](global-relative.md#a-lower-bound-against-an-oracle-chosen-later) to the equivalent membership tests. The encoding on raw graphs is independent of the varying predicate. For the second field the negative-start path of k runs from X in U must therefore occur in W with positive start. For the first field use the positive-start path of k runs from Y in U. The outer Z contributes at most one run on its own. Its binder has no path into the inserted W by [separation of grafts](global-cps.md#one-argument-with-two-separate-lower-bounds). The W there occurs positively, so it must have the positive path from Y.

Replacing W with O or any closed type fails. The two choices above realize the alternatives at the indicated depth. This lower bound concerns a **fixed public interface**, not arbitrary carriers for the original problem. The large types G(X) and G(Y) are already visible in the two arguments. Keeping the pending domain G(X) of the inner producer would suffice here.

## Checks and boundary

On local df1215d plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/crossings.py` (SHA-256 `ef553669d62ccda7e11a9a27391ae2a77fdb037b683e50685e9940711062d5b8`) passed fourteen typed checks with 238 cached contractions. It checks the detour, original pending operation, failure with the unmodified observer at the default, the repaired operation, and both mixed choices for k from two to six. At those k it checks the four relevant relative ranks. Independent readback checked the two kinds of factorization and the replay, including keeping together all copies of x within the selected observer. The general proofs are ordinary arguments.

The original problem is **open**. Bare transmission and the later type request can take different routes. At an interface with mixed terms the hidden type can be forced to contain a genuinely expensive dependence. The next question is whether one can store the public arguments of producers **inside** an observer, including ones called with different inputs, without transferring arbitrary private types.
