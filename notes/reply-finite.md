# Recording all the package tags

14 December 2026 · 17-AV · [Issue 80](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/80) · [Base 0b614d1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0b614d1a57d02becc792aa44f6753fdfe655ea47)

**The reply that defeats every test on constants still has no full recursor.** It uses its package twice, both times at the same type. A handler that uses every tag distinguishes it from any finite set of such observations, even if the reply chooses the set after seeing its environment.

## Statement

Keep the [constructor Cₘ, type variables A,B,Z,D and context ΓD](reply-functions.md#statement) of #78. Let m:H D be a typed reply. Suppose that at every tested lower environment there is a finite set I of indices such that for all closed graph values q,r

    (∀i ∈ I, q[i] = r[i])  implies  m(q) = m(r).

Here q[i] means the result of applying the graph value to the lower tag at i. Equality compares the entire result before the three remaining arguments. The two packages need not be typable. The list I can depend on the environment. It must work for all q,r there.

Then for P X = ∀Z.Z→X no closed R of the required type satisfies

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p

on open Y,s,p. For the finite case alone take the lower A named by any d and D = A→trees. The tested environments are all [Good](../formal/FrontierResearch/Layered/Environment.lean) environments in ΓD with those predicates, arbitrary named predicates for B and Z, and the tag of D equal to 1. In this context type indices 0, 1, 2 and 3 denote D, Z, B and A respectively. Thus the premise `ζ 0 = codes.get 1` concerns the receiver D. A method allowing other choices of D is given below.

## One handler for every finite set

For a private choice D = S→trees define F(q)(x) to be the marked tree node whose child at tag i, ignoring the extra argument, is

    q[i] id id ⊥ x.

At a passing package, for each i choose its hidden lower predicate D, with two identities and bottom at L D. The result belongs to D. Thus every child is accessible for passing x in S. A node with accessible children is accessible. For each output token this graph function requires only finite input evidence. The node has a marker even at the bottom package. These facts make F an allowed [lower sample](../formal/FrontierResearch/ReplyFinite/Handler.lean).

Fix I. Choose an index j+1 larger than every index in I. Compare bottom with the closed graph package that asks for the private token j at the first argument and, if present, returns the ground point after the four further arguments. No tag in I supplies this token. At tag j+1 the child of F on this package and bottom x is the ground point. On bottom it is bottom. Hence F fails the finite dependence property for every I. The [pulse proof](../formal/FrontierResearch/ReplyFinite/Pulse.lean) uses one finite demand. It never computes a negative test on arbitrary graph inputs.

Now the [policy of #79](reply-growth.md#a-different-handler) applies with F. Each probe fails at its own marker by copying F. On the indirect request it copies the actual lower reply, which differs from F. The direct call is silent by size. The actual constructor output passes and the [open step](layered.md#use-the-open-equation) gives the contradiction.

## Which terms qualify?

Suppose m converts to λq:Q D.b. Require each occurrence of q in b to occur immediately as q[E], where E is either one of A,B,Z,D or any compound type. The compound may mention locally bound variables. Other uses, including a bare q, are outside this syntactic condition.

The possible lower tags are zero and the tags of A,B,Z,D. To see that this suffices, compare the interpretations with two packages that agree on those tags. Traverse b with the term index of q and the count of local type binders. A term binder increments the first index. A type binder increments the second count and preserves all four earlier tags by shifting their positions. An earlier variable supplies its original tag. Every compound supplies zero. At a direct type application of q use the assumed agreement. Other applications preserve equality, and abstractions use equality on closed arguments. This proves the condition by induction. The [checker and proof](../formal/FrontierResearch/ReplyFinite/Syntax.lean) then use soundness of βη on the two endpoints. The checker is only sufficient.

In particular [the reply m*](reply-growth.md#a-limit-of-constant-packages) applies q at D in both fields. Its constructor still has open recovery and iteration. A different example calls q at B in both fields using the maps b ∘ f and g ∘ a between B and D. It satisfies the same test. [Both examples](../formal/FrontierResearch/ReplyFinite/Examples.lean) have no full recursor. A proposal taking the lower A and D to be equal at S = A cannot evade this test. The identity maps would give the [forbidden split](../formal/FrontierResearch/Layered/Lower.lean) between A and A→trees.

## The limit and the combined argument

At S = A = trees take the [pointwise reply of #77](reply-range.md#a-typed-replacement). Use its lower maps a,b and operation l at D = A→A. For the outer handler h, on input p form the tree whose child at i is p[i] a b l. This passes H A by the same choice of D at every tag. For fixed x the two changes of type inside the reply are still identities on all closed graph values. At each tag t the last argument is bottom and the inner computation gives q[t] id id ⊥ x. Applying tab to the function of x gives **exactly F**, even on untyped closed graph packages. The [pointwise calculation](../formal/FrontierResearch/ReplyFinite/Pointwise.lean) checks arbitrary closed tag arguments before using graph extensionality. The term uses q at a locally bound type. It fails the semantic finite dependence test in this environment.

For every constant package c(w), F(c(w))(x) = grow(w x). Every child is the same, even on arbitrary closed tag arguments. Thus F agrees with the test G of #79 on every constant, including bottom. The [combined argument](../formal/FrontierResearch/ReplyFinite/Combined.lean) permits a different choice of S for each description d of A, provided d differs from the description of S→trees. In each tested environment any one of finite dependence, strictness at bottom or the [range bound](reply-growth.md#two-sufficient-conditions) suffices. The same F works for all three. In particular the pointwise reply is excluded at S = A→(A→A) by its fixed final map.

**Remaining question.** Can a typed reply use a locally bound type in an essential way, return a nonbottom value on the bottom package and avoid the range bound even after S is chosen for that reply? The argument gives sufficient tests. It provides no classification of all replies in this constructor or of arbitrary representations.
