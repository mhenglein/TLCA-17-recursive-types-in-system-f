# Testing both directions at the public arguments

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721781354) · local f778b7e5cb1d0c781e1d416567658fdb31c64db6, main c0528d5.

## Route

The [relative rank](global-relative.md) bounds a retraction of argument lists. Its upper test still includes fields from type operands chosen by the encoder after it has received a fresh type X. The decoder may in turn use those operands, or return earlier callbacks under an abstract variable. Try to eliminate **both** sorts of private type from the upper test. Check the arguments of public calls at the time of the calls. Instead of guessing every intermediate choice at once, let the two programs alternate their choices. Costs should then be borne by actual subexpressions of the common type.

Use the fixed positive body Z(V)=∀A.(V→A)→A and arbitrary finite closed T, encoder and decoder. A split Z(T) ≤ T is [necessary](global-cps.md#route) under the full law. The same test applies to H with b:O, O=∀B.B. The immediate aim is a bound on fresh choices that works on mixed types even with unlimited private operands and opaque exchanges. For a global contradiction one would need strict loss at every T. Check for duplicated positions, repeated choices at one spine and detached high components before inferring that. Test also the actual Joint and Binary equations. Stop or pivot on the exploration limit.

## What gets tested

Use the [isolated application](global-projection.md#one-free-input-on-each-side)

    (E p) · Ω =βη p[Y] f

at arbitrary p:Z(T) and f:T→Y. Use independent auxiliary variables, supplying them by elimination from b if necessary. Call the side E p the encoder side E, the side supplying Ω the decoder side D. Use β-normal η-long forms on both sides. Mark the shared type T public, and all other types, including the two *outside* copies of T in the types of p and f, private to their sides. A type operand has its own private constructors. A variable in an operand keeps the type it received. Use [marked typing](global-projection.md#the-first-entry-of-a-fresh-type-into-this-call).

Perform the following three weak-head calculations, retaining closures. These concern one use on each side.

1. Expose p[Y] K. Open K with a fresh z:T.
2. Expose f J. Open J with a fresh mixed list Σ down the result spine of T.
3. Expose z · τ. The type entries of τ are exactly the fresh type variables of Σ. Its term entries are the corresponding fresh term variables up to βη.

Indeed K is convertible to f, then J to z. The applications to the fresh lists are at atomic results. The original long occurrences of p,f,z have their whole spines, so each displayed argument originates in the syntax of that variable's own side. In particular the fresh list enters introductions on D's side. The last list is given by E's syntax in the environment reached by the calculation. The same reasoning works with different source and target, p:Z(S), f:S→Y, z:S and Σ for S. Keep T for the public target.

Work in the [closed graph semantics](global-dependence.md#a-finite-graph-of-choices). Use bottom at the free terms other than the term variables of Σ. Fix the codes of all free types. Use first-order menus unrestricted except at finitely many rigid labels wider than all relevant operands, with all free codes O. In particular all actual type arguments of the finite head calculation have unrestricted tags. Choose the widths after fixing the syntax and the head calculation. Raw graph values depend on the chosen codes and graph arguments, never on predicate choices. No demand that a raw graph be a denotable term is made.

Give the type variables of Σ arbitrary candidates at their codes. Give the term entries arbitrary closed graphs. The following game concerns **just calculation 3**, after the two earlier calculations with ordinary canonical predicates. Keep all earlier assignments fixed. The event list is finite and is fixed even before assigning graphs.

* At a contraction of a public universal, the side supplying the type chooses a predicate at the actual code. If the actual type is literally one of the fresh type variables of Σ, require its assigned predicate. Test this before interpreting the free type variables by codes. This rule also applies to a bare variable sent back by the other side.
* At a contraction of a public arrow, test the graph of the supplied argument at the public domain, under the choices at the enclosing public binders of this copy. The first failed test loses for the supplier.
* There are no choices or tests at private contractions. If no test fails, D wins.

A public positive position has D supplying the argument. At a negative one E supplies it. Type and term steps use the same convention. The extra applications of Σ are private. Their inputs are the subject of the game.

**Claim.** D can win if and only if *all* the term inputs of Σ pass at their own domains with the given assignments. In particular one can vary just one input and use bottom for the others.

### Why the private contractions are safe

Verify typing for **one side at a time**. The opponent may supply an arbitrary predicate even for a closed compound. Ordinary simultaneous substitution in a single unmarked derivation would silently replace that predicate by the compound's interpretation.

Use a head machine with closures, equivalently β substitution delayed at variables. A closure records its original syntax and the assignments to its free variables. A neutral variable applied to a list puts the list, with its supplying environment, before the pending arguments and looks up the variable. An abstraction receives the next argument in its own environment extended by that binding. These steps unfold to the given weak-head steps. In particular an argument is never reduced under an abstraction before its use.

Keep the following description of the actual type at a match. Start a tree at the shared T and at each private initial type. Start another at every occurrence of a compound type operand when used, with the syntax and side of the operand. At a free type variable point to the tree already supplied for that variable. At a bare type operand take that earlier tree directly. Use separate terminal symbols for still free type variables. Under a universal maintain the usual local binder until opening it. Opening a binder gives its variable a pointer to the supplied tree. Each new instance of the body has its own assignment. Going to a domain gives the indicated subtree with the enclosing assignments. Going through a variable follows its pointer, including the assignments **already on that tree**. These instructions amount to ordinary capture-avoiding type substitution with the boundaries of the operands retained.

There are two different pieces of information at a type binding.

* The pointer gives the actual tree, including the origin of any compound structure.
* The predicate to be used for this variable *in the receiving syntax* can be different from the interpretation of the tree at that pointer.

For the public tree use precisely the game's predicate at each opening. For a private tree owned by the side being verified retain the predicate environment where the tree was formed. At openings inside it use the interpretations of the supplied operands in that side's local environments. No predicate agreement is required inside the opponent's private tree. Earlier bindings in both cases use their canonical assignments.

To see the matching invariant explicitly, read the two long derivations by introductions at compound goals and by a variable with its whole list at an atomic goal. For an atomic comparison the result variable and the goal variable agree **before** any environment is supplied. In particular they point to the very same tree after lookup. An equality of two accidentally equal closed types is never used to join trees.

1. Starting at a nonvariable goal of a tree, introductions follow its result spine down to the variable. Starting with eliminations on the same tree follows the very same spine. An arrow on it sends its domain, with exactly the preceding assignments, to both derivations of the argument. A universal on it extends this instance by the one supplied tree. On the supplying side, further positions in this instance use the operand written there. On the receiving side they use the bound variable. This is just the typing rule for the next elimination or introduction.
2. There can be further introductions or eliminations from a type inserted at a variable. Resume then in the tree at the pointer. The first position of an inserted compound belongs to the side which supplied that compound. Its introductions and eliminations both belong to that side, by long typing. For a bare variable there is no intervening position. Passing a variable on can give it another local predicate. It does not relabel or reinstantiate the older tree at the pointer.
3. At a term variable lookup the supplied closure was checked at the very domain assigned at the binding. At a variable domain follow its pointer on both sides. In extending the pending list by the eliminations at a neutral head, the join to the old list is the atomic comparison above. This accounts also for a lookup going straight through several identity functions, and for returning a value in a private operand to its original side.

This proves the tree invariant by following the machine. Equivalently, at each spine read the pending eliminations in order, opening the indicated type variables when their arguments are reached. A compound operand used again in several subsequent domains of this application is the same instance with its same free environment. Instantiating a universal *in* that compound later gives a new body instance for that use. No public constructor arises from expanding a variable. Thus for each public event its enclosing public choices are precisely earlier openings on its path in a copy of T. Copies can share a prefix.

For either side play **canonically on that side only**. At its public type applications choose the interpretation of the written operand in its current local predicate assignment. This is permitted. The rule about fresh variables holds since a compound cannot specialize to one, and a bare variable with such an image has the assigned predicate, by induction on the bindings. At private type applications of that side use the same convention internally. At public type receptions use the opponent's choice.

For the side playing canonically, each domain along a public spine now has its public test as its local interpretation. At a public universal supplied by that side this is the type substitution lemma with the chosen interpretation. At a received one it is the assignment to the variable itself. At a private spine of that side the same argument uses the retained free environment of the operand, then the type substitution lemma at each opening. In particular the two ends of a private arrow agree on the interpretation of its domain. This last assertion concerns the *arrow*, even when the whole arrow was earlier hidden under a variable with an unrelated predicate. The pointer invariant gives the same defining environment for its constructors. It makes no assertion that a graph passing the unrelated predicate passes the arrow.

Consequently, as long as all earlier public supplies from the opponent passed, the verified side retains passing assignments to its local terms, provided it started with such assignments. At a private term binding use typing of the supplied argument in the supplying closure and the domain agreement just proved. At a public reception use the test. When sending a public term, typing in this environment proves its passage. This is induction on bindings and uses of closures. A jump through a term variable requires no inference from its semantic value to the typing of its producing closure. That closure keeps its *own original* assignments. The graph of any closure used here is its ordinary value in those graph assignments. Following the machine or unfolding the delayed substitutions gives the same graph by substitution.

If Σ passes, use this argument for D. No D supply can be the first failure. Conversely use it for E against a winning D strategy. The initial E assignments pass, even on a failing Σ, since these extra inputs enter only D. E cannot lose first, hence every public supply passes. Now apply local typing to the E expressions supplying τ at the last head z. All their type operands are bare fresh variables after substitution and have the prescribed predicates by the rule above. The graph values of the terms are exactly the inputs, by open conversion on raw assignments. Thus Σ passes. This proves the claim. Independent readback identified the lexical type environment and the atomic comparison as essential to this argument.

## Which choices have to carry the fresh predicate?

Pinning all uses of a fresh variable as above can make an *earlier* choice in the same public branch depend on the fresh predicate. For instance in C(P)=∀Q.(Q→P)→P a test of u:X→P at Q=X can connect an earlier unknown P to X. Even if Q has no descendants, the question whether a P exists can have a quantifier. A proof by dropping every group above a pinned variable would be invalid. This issue was found in independent review.

Use instead a different rule in the same game. For each final type variable X of τ follow its bare-variable provenance back to its supply from Σ. These are literal substitutions of variables. Between the endpoints there is a sequence of public transfers in time order

    D→E, E→D, D→E, …, E→D, D→E.

There is at least one, by the different sides of the external lists. Private transfers in between are on one side. The sequence is a chain because a variable has just one binding, even if it has many uses. Distinct final variables have disjoint chains. All these events are after the start of calculation 3.

* At the first D→E transfer of a chain require the predicate for X.
* At each subsequent D→E transfer on it require the predicate chosen at the immediately preceding E→D transfer of that chain.
* Leave every other public choice free, **including** all E choices. In particular other copies with the same literal type may make independent choices.

The claim still holds. For the forward implication D plays canonically. A bare operand between two public transfers has kept the predicate of the earlier receiving binder, by the private substitution lemma. Thus every required choice of D is its canonical one, even if E has chosen a completely different predicate for the same code. For the converse E plays canonically. Along each chain the initial predicate is now preserved through *all* its transfers. In particular each final type argument of τ has its required predicate. No other identification was used in the two typing arguments.

### The winning formula

Fix just one term entry x of Σ at type U. Use bottom for all other term entries. Vary the predicate for one type slot X. All graph operations on x in the game are fixed by the syntax and codes. Write the formula for D winning from the end backwards, starting with truth.

* At a public term supplied by D conjoin its test. At one supplied by E disjoin its **negated** test.
* At a free choice by D existentially quantify the predicate. At a choice by E universally quantify it. At a forced choice insert the specified parameter or earlier variable.

Ranges at these events consist of all candidates containing bottom. Guards for that condition are first order in the predicate. Keep the full tests at the public term types, including their own internal quantifiers. Those tests have variable graph inputs but there is no move choosing a graph during the game. In particular a guard is one Boolean result applied to the **actual argument**. There is no need for a quantifier over functions of the opponent's predicates.

The game claim makes this an exact formula for passage at U. Every quantified predicate comes from public syntax, either a choice at a public binder or a quantifier in a public domain test. Their signs in the formula are **opposite** their signs in T, with + denoting universal. For a positive public arrow D supplies a term and its domain occurs negatively in T. A negative arrow gives the opposite convention. Private operands formed even after the arrival of X make no contribution to this list. Earlier choices are fixed independently of X. They can be included in an oracle for the [relative calculation](global-relative.md#a-relative-rank).

## A type criterion for mixed public arguments

Form the [group graph](global-dependence.md#a-finite-graph-of-choices) of T. Delete all groups on the **leading result spine** and their incident edges. Inspect undirected components of the remaining graph, retaining the original signs and edge directions for the following condition.

> In each component either all binders are negative, or there is just one positive **binder**, in a group with no incoming edge, and every other group in the component is reached from that group.

**Exclusion.** If T satisfies the condition and a term domain U of the leading spine of S has r⁻ₓ(U)>0 for some leading type slot X of S, then Z(S) does not split into T, even allowing b:O. Take S=T for a necessary condition at the recursive carrier. Both programs can vary. In particular this result permits a leading variable in both signs in the same argument and unrestricted private type formation on both sides.

### Proof

No event on the leading spine of T remains in calculation 3. Its unique use was completed before p. All earlier choices, including any made off that spine, are fixed. Use the winning formula with the second rule about choices. The following details justify reading it in terms of the finite graph of the type even if there are many dynamic copies.

1. First consider a gate, meaning a public term test or its negation. The still variable enclosing public binders occurring in the domain of this test are all in one component if there are any. Two on one spine are grouped by this child. For two on different spines the earlier one is free in a child assigned to the later one's group. When reading an inner domain, take the child *containing* that domain. This also proves the corresponding assertion for an inner group in the gate reached from one of these variables. Quantifiers internal to a gate but outside this dependence can be treated by the relative upper bound with the enclosing variables as sources.
2. Before the identifications along chains, the same statement holds for **copies** of components. In a component with a positive root, every other group is syntactically under that binder's spine, with each step of the path witnessed in a child using the previous variable. Each dynamic occurrence below it has a unique enclosing copy of that root. The whole group on one spine uses that same copy. A gate using any of these variables sees just one such copy. A group internal to the gate with dependence on one of the variables cannot have an independent new positive root, since that would give an incoming path or a second positive binder. Thus, apart from detached tests, a component with a positive root has at most one existential game choice in each copy, at the root itself. If that opening predates calculation 3, its predicate is fixed. Components with only negative binders have only universal game choices.
3. The only new links made by the second rule go from an E choice to a **root** where D copies it. A first D supply on a chain instead sets a root to a parameter. A copy with an unrestricted existential root can never be reached from the parameter X, even by undirected links. Indeed each linked root has only one source, its earlier universal choice. Group all choices in a copy together. Starting at its root, follow the incoming link, if present, to the group of its source. Times strictly decrease between linked roots. The process ends at a parameter, an unrestricted root, an earlier fixed value or a collection of negative binders only. Each link has endpoints with the same end of this backwards search. Collections of negative binders alone receive no links. Thus every component connected to X after copying has **only universal choices**. A vacuous binder having no group may also occur in a chain. Treat it as an isolated singleton with the sign of its spine. It has no gates using it as a type variable and the same reasoning applies.
4. Put in an oracle the earlier fixed predicates and the detached truth sets in the relative upper bounds of gates. For a gate in an X component all dependent internal groups have universal sign in the winning formula, by steps 1 and 2. The gate is therefore Π[1] relative to the oracle and the remaining free predicates. For gates with no dependencies just put their truth sets on graph arguments in the oracle. All these choices are independent of X.

To justify discarding the other components despite time order, keep the graph arguments fixed as parameters. Eliminate quantifiers of the game from the inside out. At each stage use a finite positive Boolean combination of separate factors, each depending on predicates from just one component. For an existential quantifier write a disjunction of conjunctions and extract from each conjunction the factors independent of that component. Combine the remaining factors under the existential into one factor. For a universal use a conjunction of disjunctions. Predicate ranges are nonempty. Guards on individual choices may equivalently stay with those choices. No negation of a whole factor is needed. This argument is finite even though a quantifier itself can have an infinite range. It applies because every gate was evaluated at a fixed tuple of graphs and each gate is used with its indicated sign.

When all game choices are gone put the truth sets of the resulting factors unrelated to X into the oracle, as sets of tuples of graphs. In the factors involving X only conjunctions, disjunctions and universal predicate quantifiers have been used on Π[1] gates. Hence winning is Π[1] relative to a single oracle B and X. As in the [relative lower bound](global-relative.md#a-lower-bound-against-an-oracle-chosen-later), use a negative path of one run reachable from X in U. Fix its menus and the other free predicates **before** collecting B, and supply X_B afterwards. Passage at U is then outside Π[1] relative to B, whereas X_B itself is first order in B. This contradicts the exact winning formula.

### The two reader carriers

In [the reader notation](global-projection.md#reader-controls-and-two-misleading-candidates), take T=N=∀A.(Q(A)→A)→A with

    Q(A) = ∀B.(B→A)→(A→B)→L(B)→A
    L(B) = F(B)→(K(B)→B)→B
    K(B) = ∀I.(I→B)→F(I)→B.

Use F(V)=∀C.C→V for Joint and F(V)=Bool→V for Binary. In each, after deleting the leading A, the component at positive B contains just B and the negative I of K, linked by I→B. The reader's own binders are separate singletons. At the leading domain Q(A)→A, B is reached from A and has negative sign in that domain. I gives a second run. The relative depths are (1,2). Hence neither carrier supports a split for **Z or H** by any programs. This also rules out their corresponding full laws. [C097](../research/claims/C097.md) concerns a different body P. The two actual reader equations at their own bodies have no open continuation to isolate in the first step above.

Here is a control for the copying rule. Put U(A)=Z(A)→A, S=∀A.U(A)→A, R=∀K.S→U(K)→K and J=∀B.R→U(B)→B. Encode p:Z(S) in Z(J) by

    E p [A] g = p[A] (λz:S. g (ΛB.λr u. r[B] z u)).

Use A=Y and

    g j = f (ΛX.λx:U(X). j[X] (ΛK.λw:S.λv:U(K). w[K] v) x).

The answer is p[Y] f. In long form the occurrence z in the encoder receives an η expansion starting at a type slot C. On reaching z the successive bare transfers are X into B, B into K, K into C. The last choice copies K. The public type fails the criterion, as it must.

### Why discarding every private return fails

A separate control suggested in independent review explains why the [finite unfolding](global-unfolding.md#mixed-replay) cannot just drop all the leaf branches. Take S equal to Bool or either reader carrier. Use

    M(Q) = ∀A.(S→Q)→(Q→A)→A
    T    = ∀Q.(M(Q)→Q)→Q
    E p [Q] k = k (ΛA.λu g. p[A] (λs:S.g(u s))).

Take W=S+Y with Church injections, c=[f,id] and h r=inr(r[Y] inl c). Then c((E p)[W] h)=βη p[Y] f. The s sent to u arrives after h receives its field. This split has source Z(S), with S different from T.

**No** layer starting with O and iterating Q ↦ Z(M(Q)) can contain Z(S) by retraction, even allowing b:O and changing both programs. To see this take the graph interpretation with all downward closed candidates containing bottom at every tag. Type interpretations are downward closed by monotonicity in the function position of application, so this choice admits every instantiation. Closed graph unions are closed and application distributes over unions in function position, by the [single-token definition](../formal/FrontierResearch/Model.lean). Thus O has a greatest passing graph, using the bottom-only candidate separately at each tag. If Q has a greatest passing graph q, so does M(Q). At any tag and passing u,g, use the answer candidate of graphs below g(q) at that same tag. Monotonicity gives passage of g there. All passing fields therefore return below g(q), and their union returns below g(q) too. This suffices for the original answer candidate. The same proof gives the assertion for Z(Q).

A retract inherits a greatest passing graph by applying the decoder to that graph and using monotonicity. S retracts into Z(S) by pure application and evaluation at identity. Bool has no greatest passing graph. Test its two projections at the union of the principal ideals of two incomparable closed graphs x,y, for instance distinct code points, with arguments x,y.

Nor does either N have a greatest passing graph. With b:O at bottom write b_V=b[V]. Use nᵢ[A] h=h qᵢ where

    q₁[B] u v l = u (v b_A)
    q₂[B] u v l = u (l b_F(B) b_(K(B)→B)).

At answer tag O use the same union of ideals and the graph h taking w to w[O] id (λ_.x) (λ_ _.y). It passes by choosing the union of ideals also at the inner tag O. Its two answers have no passing common upper bound. In contrast, if A has a greatest member, Q(A) has one by union since the final result belongs to A. Thus even for the two actual reader carriers no iteration of Q, or of Z after Q, on O can recover an arbitrary N by a retraction. This argument excludes those targets only. It does not assert that every possible computation needs a particular contraction.

## Checks and open step

On Python 3.13.13 at f778b7e plus the binder correction and these additions, run `python3 -B experiments/global-projection/interfaces.py` (SHA-256 `658b899efc71acd308305d67fa376bf3a98631dfd272feb5e6e1308cb53d40d1`). Ten typed comparisons and expansions passed in 291 cached contractions. They include the two actual reader controls, the displayed three-transfer example and the three late callbacks. The last two forms with a reader as S fail the public type condition, as does the identity target Z(S).

* On two-element choices, 32,768 interleaved game evaluations agreed with elimination of the unrelated component. This varies all four Boolean tables of one shape with a copied choice and a separate existential.
* Two tests of the component condition agreed on 41,272 closed types through eleven nodes. One builds the grouped graph. The other connects individual lexical binder positions occurring together in an arrow input. All these small types pass the component condition and four also have a leading field giving the negative challenge. This is a syntax check. No search through all programs is involved.
* The comparison exposed a [name collision in earlier finite tests](global-dependence.md#correction-to-the-finite-enumeration-15-december). Static review of the repair also supplied a second case with a shadowed binder. The direct checker now records all ancestor positions separately from the visible name map. Separate proof reviews checked the two views, identified the issue with a late pinned variable, and checked the revised copying argument and the two reader types.

These are ordinary arguments and finite checks. The original question remains **open**. There is now a game using the public type alone for the predicate quantifiers after Σ, even with arbitrarily many private exchanges. A component with two positive binders can still use an independent existential alongside the forced choice. Also a leading field may have no negative relative path. Can a second test use the same game at another point in the open identity to force a loss even when several choices occur together?
