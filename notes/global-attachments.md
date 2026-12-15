# Can a free parameter connect the detached paths?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7730054919) · local 4a0e250188735744ccdddd9744b9139a4627c00f, main 9f65fdc.

**Correction, 15 December.** A second public root can carry a cancelling pair of transfers. The [old individual claim below](#two-consequences-and-a-limitation) is false, and the graph for (3) must include supplies of unentered roots. The [test at a cut](global-column-cuts.md#two-conservation-tests) explicitly includes them. This does not change (1), (2) or the unrolling construction.

## Route

The [free parameter test](global-anchored.md) needs real occurrences in common term domains. At ∀A.(∀X.V(X)→A)→A the outer A occurs only as the result of the inner application. No edge from A to X follows. Try changing the type interpretation to make the former result count, starting with the public part of a single split. Keep the input arbitrary. A translation preserving only β or only the final answer on closed payloads is insufficient. Test β and both η rules when a type operand is forwarded across two different declarations, against delayed returns, the finite iterator and the actual Joint and Binary terms. Use a strict bound on self-splits if possible, seek review and pivot at the exploration limit.

## An unattached result really can move away

Let V(X) be any finite telescope of fields, independent of A. Write

    U(A)=∀X.V(X)→A,        T=∃X.V(X),        D(A)=T→A.

There is a retraction U(A) ≤ D(A) **at free A**. Send u to λt:T.t[A] u and v back to ΛX.λx.v(pack_X x). On u this gives ΛX.λx.u[X] x, hence u. This works with all type and term binders of an arbitrary telescope. The reversal on a free v gives λt.t[A] (ΛX.λx.v(pack_X x)), which can keep a different head.

For a hidden point V(X)=X the group at X would count as one from A if the terminal A made an edge. In D(A) there is no way to continue from A at all. Thus even allowing arbitrary additional paths **inside** T cannot justify adding a direct edge to the terminal in the [relative theorem](global-anchored.md). The new type has exactly one occurrence of A and it is an external result.

There is a term-level test of the attempted attachment. Change the binder in U(A) to require an extra X→A argument and the corresponding binder inside T to require X→R where R is the answer variable of the package. The modified types would be

    U′(A)=∀X.(X→A)→X→A
    D′(A)=(∀R.(∀X.(X→R)→X→R)→R)→A.

Now the ordinary relative heights at A are one and zero. **No** retraction can preserve this change on the displayed example. In the forward program R=A works, but when constructing the package in the other direction a function X→A need not return an arbitrary R. Passing a default under b gives a typed program that fails on open u. This refutes the proposed translation of all retractions, independently of its implementation.

## What a uniform extra field can do

Fix a type template K(B,X), with B an arbitrary list of free parameters. The following translation does preserve all retractions. Thread the same B throughout. On types leave variables unchanged, preserve arrows and put

    (∀X.M)* = ∀X.K(B,X)→M*.

Do not translate the inside of the added fields. For every source type variable X use a term variable k_X:K(B,X). Use b:O for defaults. At term lambdas and variables use the new types, preserving term application. At type abstraction introduce X and k_X. At instantiation at L use L* followed by k_X if L is a variable X, and by b[K(B,L*)] otherwise.

Type substitution commutes by induction, since B is held fresh. For term translation, type substitution for X by L simultaneously substitutes the indicated term witness for k_X. To verify this at another type operand M, if M=X its witness changes exactly as required. Another variable keeps its witness. A compound remains compound under substitution and its default type changes by ordinary substitution. Term substitution is direct. Thus both β laws hold, and the new witness at a type η step is precisely its own bound variable. Two η steps recover the translated head. The ordinary term η law is unchanged. The result applies to arbitrary typed open equations with the extra free context. An old b:O in a split need not be used as a source of defaults at its translated type. One may use b[O*] for the translated assumption and b itself for new defaults.

A uniform K can make a free B reach every old group at once, for example with K(B,X)=X→B. It cannot do so **from the binder of a former result variable**. Among old groups, every extra child mentions just its one local variable and no older variable of the original type. This adds no new links between old groups. An old vacuous binder can now form a new singleton. A directed path entering the interior of a K cannot leave that inserted subtree. In particular letting K itself have long paths adds the analogous suffix to both sides at every binder. This is compatible with a single iterator admitting [all finite layers](../research/claims/C028.md).

## Adding a free argument just on the path of an actual transfer

There is a less uniform operation. At **one** exterior binder ∀Y of U insert a new term argument of free type B directly after the binder. At V do the same at the set of written slots occurring on the [transfer path](global-composition.md#a-tree-for-each-fresh-type) P_Y of the open identity. Repeated visits to a written slot need just one addition. In both types leave **all** other slots alone. Call the resulting types U′ and V′. B was absent from the original problem. Assume a closed retraction U ≤ V allowing b:O and keep b. Then

    U′ ≤ V′   with B free.                                       (1)

It is important that K here is independent of Y. The new argument can therefore be given even at an otherwise vacuous binder without making that binder nonvacuous. The case of interest has Y nonvacuous. Use the original ordinary traversal with the given programs in long form and no changed case order.

Translate using K=B everywhere first. Use [structural insertion and projection](global-pruning.md#a-finite-partial-identity-is-enough) on the added domains to pass from U′ to U* and from V* to V′ in the encoder. Reverse these operations in the decoder. The insertion ignores missing arguments and the projection supplies b[B]. They keep every type slot. This gives two well-typed terms. We check their actual closed-up computation at the free exterior variable of U′.

Before considering the new arguments, the decorated computation up to the prescribed heads is the old computation with its original applications. Every type argument is translated homomorphically and is followed by an extra operand. Every ordinary application is preserved. At a public prefix the two wrappers interposed at V give an extra binding immediately after each type argument, with the original extra operand if that slot was retained and a default otherwise. Every old term argument is passed with both wrappers at the old domain. Moving an old reference through a private operand does not change its wrappers. A wrapper acts as identity when it reaches an old variable, with remaining eliminations on its actual instance unchanged.

More precisely keep a value of type B beside each delayed type assignment. At a bare application pass on the value of its lexical variable. At a compound pass the default. On receiving a binding use precisely the supplied value, subject to the public replacements. At an ordinary introduction or β step the two substitutions are the old substitution with these extra assignments, by the typing calculation above. No old term can inspect such an added argument to choose an old head. The extra arguments occur only at the new positions. Wrappers introduced by insertion and projection move down the children just as in the pruning proof, with the unchanged older bindings at the received variables. On reaching an exterior neutral the two wrappers on U send the next old arguments to the next spine with the insertion and projection interchanged. Deleted extra arguments there are ignored on the exterior variable. Thus the old visits, and in particular the actual fresh type name at each needed position, are retained.

At the head whose argument Y is required there is one more check. Its lexical variable has a chain of bare substitutions back to the fresh Y, since no compound can yield that variable. Private substitutions and copies preserve the value beside it. The ordinary public steps of that chain are precisely P_Y, by the definition using receiving variables as vertices. No replacement by a default occurs there. Hence the extra term passed to this head is exactly the fresh argument of type B. Its type is atomic and requires no more inputs. This verifies the additional part of η, proving (1). The same proof allows separate B's at any finite set of exterior binders, with a list of their arguments at each public slot, retaining exactly the indicated positions. The public type depends on the **programs** as well as the two starting types.

### A containment requirement even at a detached descendant

Say a slot is inside a group if it lies anywhere within a term domain assigned to that group. This includes unrelated quantified subtypes of the domain. For an original group G let l(G) count the longest directed path starting at G, including G. For any binder Y of U,

    max { l(G) | Y is inside G }  ≤
    max { l(H) | some written slot of P_Y is inside H }.          (2)

An empty maximum is zero. Indeed the B insertion at a marked slot makes B free in a term domain of exactly these groups. It adds no edges, groups or occurrences of old variables, and the new domain B itself is assigned to no group. Thus (2) is precisely the [relative path bound](global-anchored.md) on (1). This uses the ordinary bound from the very beginning of the identity, including the leading choices of V.

For instance if Y lies in an assigned child of a group of maximal path length and U,V have the same height, some transfer of this very Y must lie **strictly below** a group of maximal path length in V. There need be no directed path from the former group to Y. This is a constraint on real slots even when Y is carried at a detached part of the term domain.

## A separate type at each crossing, even on repeated use

Let X be introduced on an exterior spine a of U. Let a term domain D there mention X free. Choose a universal slot Y **anywhere inside D**, including on the root spine of D. Do not require X to occur within Y's scope. Let n be the odd length of P_Y and write s₁,…,sₙ for the written slots of these transfers in order from introduction to the argument supplying Y. Work in the given U ≤ V with closed types and b available. Only the branch **through the pass a** is used for the comparison below. To determine the sⱼ we previously followed the actual calculation down to Y.

Use the [components of choices](global-pass-parents.md#counting-from-the-two-ends) in that prefix, from the start. Retain separate executions of every public opening, with edges for two choices occurring free together at a public argument gate. Now add n vertices called columns. For each argument gate, include also column j if the written domain of the gate contains the slot sⱼ. Join all these vertices at that gate. A column is shared across such gates. Distinct indices j always have distinct vertices, even at a repeated sⱼ.

**Add the following gates, omitted originally.** Use one gate per independent public root opening after the prefix, joining all columns whose transfer descends from that opening, including transfers at the root itself. This is a separate gate per actual root copy, even for repeated calls of the same written decoder input. The whole public type is closed before decoration. Thus no old choice is incident to such a gate. Use this convention in (3) and its refinement below.

For each component C put

    N(C,X) = total alternating weight of the transfers on P_X in C,
    M(C,Y) = sum of (−1)^(j−1) over columns j in C.

Use the old weights +1,−1,+1,… on P_X. **Claim**

    N(C,X) = M(C,Y)   for every C.                               (3)

In particular a single isolated column is impossible. The signs are needed even though X and Y have different introduction passes. The calculation of Y itself, including any choices at the actual sⱼ, need not have begun.

### Sending the arguments

Use distinct free types B₀,…,Bₙ₊₁ and new variables mⱼ : Bⱼ₋₁ → Bⱼ for j=1,…,n+1. Give mⱼ **only** to the party that sends the j-th transfer of Y. Give mₙ₊₁ only to the party that supplies Y to its required exterior head. These owners alternate in order. Let I denote the party that introduces Y. Thus I has the odd maps including m₁ and the opposite party has the even maps including mₙ₊₁.

On the public interface V add at slot s a list of term arguments at Bⱼ for all j with sⱼ=s. At Y of U, on the I side add one argument at B₀. On the opposite side add one argument at Bₙ₊₁. No other exterior change. These are **separate typings** for the two programs. Both parties use the same modified V. Neither needs a parameter at the other party's endpoint.

Here is a direct implementation. Use the uniform translation inside each program with a list of n+1 arguments at B₀,…,Bₙ after every universal. For a bare variable pass all its received arguments on unchanged. For a compound send defaults. Adapt the four boundary types structurally as in (1), with these rules at the added arguments.

* On public **supply** from a program, for position j in the list at s use mⱼ applied to its internal argument numbered j−1. On **reception** carry the supplied terms into the corresponding internal positions j, with defaults elsewhere. This only calls for mⱼ on the designated side. The supplying side of a written slot is fixed by its sign, irrespective of which visit opened it.
* At an exterior introduction of Y carry the new input into position zero, defaulting the others. At the corresponding head use mₙ₊₁ applied to the internal position n for the new argument. Elsewhere supply defaults on entry and forget on exit.

Use the same transformations recursively in the term domains, interchanging supply and reception. As before the wrapper acts as identity at a variable and the extra term arguments have types independent of the supplied operand. This describes well-typed structural maps even before any identification of the B's.

On merging the B's at B and putting all m's equal to identity, the computation gives the entire open identity at U′. In fact on the actual path reaching the j-th transfer, the previous internal position j−1 is still the fresh extra input up to identities. This holds initially and is preserved at every public transfer on the path by the rules. Private transfers keep all entries. The required type argument is bare, so the same path supplies the final position n. Sending all positions for that written slot at once avoids inspecting the number of previous executions. Other positions can have arbitrary values. No new argument is required of any other surviving exterior head.

### The comparison game

The following original argument through the unit shift is retained for comparison. It did not account for the initial supply on a new root. In particular, a typing of E with its own maps does not give a passing initial supply when checking D with **its** maps. The proof of the corrected statement by summing the frontier equations appears [below](#distinguishing-actual-calls-in-3).

As in [the two endpoint games](global-pass-parents.md#a-game-on-the-whole-segment), vary the predicate pins of P_X along its transfers. Give all B's a common unrestricted code. Assign a separate predicate to each column Bⱼ, with j from 1 through n. The raw graphs of the m's are identity. When playing canonically on one party, set the predicates equal at the ends of each map on **that party**. No typing of the other party's maps is needed in that direction. Thus the canonical strategy uses column predicates paired in consecutive positions. At the endpoint on the verified side its B₀ or Bₙ₊₁ has the predicate of the adjacent column.

More precisely, read the column list starting on the party trying to establish passage of the input at D. Reverse the list if that party is not I. In this order that party needs columns 2 and 3 equal, 4 and 5 equal, and so on. Its endpoint uses the first column. The opposite party needs 1 and 2 equal, 3 and 4 equal, and so on. Its endpoint uses the last column. Reversal does not affect the weights. These are exactly the two conditions for the pin lists along P_X, with its own orientation.

Take the input in D to be the [comparison graph](global-dependence.md#building-tests-at-a-prescribed-type) for equality of two independent rows at X and the newly added B. All other exterior inputs up to this pass have graph bottom. The two D types, differing just at the new argument, give identical tests when their endpoint predicates agree. There are no other occurrences of these B's in D. The head calculation to a is unchanged except for the new terms. In the public game the extra argument tests at a slot itself are isolated tests on their columns, as each has just the free type Bⱼ. Equivalently these supplies have graph bottom along this prefix, since the fresh extra exterior argument has not been introduced yet. All earlier public domains see the extra free types exactly at the slots they contain. No other occurrence of a B can enter a written gate. As in the relative argument, actual type operands involving B's do not affect the ranges of the played predicates.

Use the forward equalities when the incoming side is verified and the backward equalities when the outgoing side is verified. The earlier private typing argument still applies. For that side every available m has equal predicates at its endpoints. Each exterior neutral earlier in the branch is handled with the declaration of that side, including the changed future argument. In the backward implication the raw graph supplied at D is the original input graph by the merged open identity. Indeed with codes equal, m interpreted by identity, and the same graph arguments, all assignments and all computed graphs are those of the merged calculation. No term substitution from one program into the other at differing exterior types is being inferred. These facts yield a win when the two starting rows agree, and a loss when the two final rows disagree.

Now apply [the unit shift](global-pass-parents.md#shifting-the-indices-in-one-component) to P_X and the list of columns. In C raise the height by one at odd positions and lower it by one at even positions, on each list, holding it elsewhere. Forward uses the lower of the two heights at each position, backward the higher. Both forward endpoints have height zero, and the backward endpoints have heights N(C,X) and M(C,Y). All varied pins in C increase by one. The finite factors for those pins see no varied pins outside C. The same homogeneous set argument rules out opposite outcomes. This proves (3).

## Distinguishing actual calls in (3)

One can in fact apply (3) with the following **smaller** incidence relation for a column j and an original public gate. Retain the gate only if its actual term argument reference is an ancestor of the particular transfer j, counting the immediate reference used for that transfer as well. Keep the original relations on old choices in the prefix. Use this rule for all the columns at once.

To justify it we first separate every visit in the finite open identity. The idea of using distinct entries was suggested in review. Unlike the [two-time allocation with private records](global-reverse.md#more-than-two-versions-before-cutting), here we can expand **every type** and never change a compound operand to a record. Choose an integer k larger than the number of term lookups in the entire old unshared traversal. For every type, including private syntax, form

    X⁺ = X         (∀X.R)⁺ = ∀X.R⁺
    (R→S)⁺ = R⁺→…→R⁺→S⁺             with k domains.

This commutes with all type substitutions. Give each term binder k distinct inputs. At each application supply k versions of the argument, typed independently in the same expanded environment. At each variable use choose one of its k versions. One may use a default at an unneeded subterm. Translate type instantiations with the expanded operand. Use b at its original type O=O⁺.

At U use the structural maps i:U→U⁺ and r:U⁺→U. At an arrow i takes k arguments and uses just the first, sending it through r. The map r supplies k copies of the smaller input sent through i. Continue on the codomain. At a universal forward the type and continue. These are typed maps on U itself, acting as identity at a variable. They have r i = id. Use i on the exterior variable, repeatedly if necessary, and r on the final result. Thus **no expansion is required of the original outside input type**.

At the public V use a list of k independent declarations at V⁺, each with a separately generated encoder. Generate the choices by following the original traversal down every branch of its η tree. At an ordinary variable lookup that enters a delayed term choose a globally unused entry for the binding, also for the original public input. A slot applied to an argument therefore enters an unused version of that argument. At a surviving exterior neutral use the first version for the argument to be visited, through the structural maps. Under the result projection an exterior introduction receives k copies of the old fresh argument with the insertion. No old term variable acquired from one of these insertions becomes an ordinary delayed input needed later. It is an exterior neutral when reached.

Here are details about the static choices. Treat an argument as k unevaluated pieces of syntax with the same lexical scope. Only one entry into an application is needed to supply this list. The root of the decoder is generated once. A new piece entered by variable lookup has not been generated before, since the index at that lookup was unused. At a head in a generated piece follow its function part, introductions and type applications just once. None of these operations evaluates an argument before entry to that argument. A private type step creates no new invocation of term code. Every entrance into a term argument is either by such a lookup or by taking it as the indicated child of a surviving neutral. In the latter case each child is taken only once, and that application to the neutral does not bind the argument for lookup elsewhere. An assignment inherited through an earlier argument maintains its **whole list** of entries. Consequently no occurrence being generated requires two incompatible static choices. The old delayed substitutions determine the original counterparts of all these entries. Fill the finitely many unused versions by defaults.

Induction over the traversal now keeps the old type arguments expanded and the old term references replaced by their lists of corresponding closures. The old head reached at a surviving exterior variable has only fresh type operands, unchanged by expansion. Pushing its structural maps forwards exposes exactly the required arguments with their projections. The answer is the old open identity at U. Public visits have the old signs and unchanged bare-variable paths. Each public term slot now has k copies but only one copy can lead to a given visit. Actual ancestors are exactly written ancestors of that visit in its selected root and domain copies. This proof uses the particular head calculation. Arbitrary choices of entries would not preserve β.

The original final step was as follows, with the missing initial gates now understood. Apply (3) to this new list of public inputs. The argument for a list has one root per declaration and the same game for their supplies. There is no need to turn the list into a Church product. For the ordinary choices, copies of term gates at one visit have the same free public assignments as before. For the added arguments, the domain copy at a gate contains exactly the columns descending from that actual reference. In combining copies back into the old gate one should **retain the distinction of its term argument copies**. Specifically, include one gate for each child visit made using that argument anywhere in the traversal, with all the old free assignments and just that child's columns. Allow a gate with no columns for unused copies. In particular two columns descending through *different* child visits do not meet via that gate alone if it has no old free assignments. Equivalently use this statement about the expanded gates to define the smaller relation. This proves the refinement.

**Proof of the corrected claims.** Apply [the frontier equality (2)](global-column-cuts.md#two-conservation-tests) to the expanded list. Its proof uses the unrolling and the separate map construction, independently of (3). Join the Y transfers under each unentered root as just prescribed. Every other frontier gate is an actual argument copy at an opening of the prefix, with exactly its old free choices and its descendant columns. A gate with no columns can still join old choices. All these connections remain in the refined graph here. Adding the earlier entered gates or further old links can only join components. Summing their signed equations proves the refined (3). Forgetting which argument copy contains a given written slot adds links and gives the written-slot version, retaining the initial gates. Neither step can be used to remove a root gate.

### Two consequences and a limitation

**Retracted statement from eaea7b8**

> A transfer of Y in this test cannot be at a new independent public root. Its column would occur in no enclosing gate and would violate (3). More generally **each actual transfer** of Y must have a proper public ancestor already visited by the end of a. This works also at vacuous Y when the type operand must survive literally. In the one-root case the condition on the root alone is vacuous.

The [two-root split](global-column-cuts.md#a-cancelling-pair-on-an-unentered-root) has weights +1,−1 at and below a new root and +1 in the original root. Even with one written decoder input the first column at the new root would be isolated under the old written-slot rule. The correct statement is that **the signed total under each unentered root is zero**, by the frontier equation. It follows that some transfer of Y must be below an already opened spine, but the individual claim fails.

I rechecked the [height-one deduction](global-transfer-matrix.md#a-descent-the-counts-alone-miss). It uses incidence to a component with nonzero X count. The added root gates have no old choices. An original component without any incident column would still stay separate, contradicting (3), so that use survives. The same reasoning preserves the [one-column countertest](global-transfer-matrix.md) there. Both uses need the actual-copy graph. The references in [the affine argument](global-affine.md) and [the terminal argument](global-terminals.md) use only the separation of entries.

For a concrete use of the signs, let K(A)=∀Y.Y→A and S=∀A.K(A)→A. Use Bool with its two projection terms. Let

    R(A)=∀B.B→K(A)→Bool→A        V=∀A.R(A)→A
    e z[A] r = z[A] (ΛY.λx.r[Y] x (ΛC.λw.r[C] w (b[K(A)]) false) true)
    d v[A] k = v[A] (ΛB.λx m t.t[A] (m[B] x) (k[B] x)).

The answer is z by βη. Y goes through B, C, B, with just two written slots. Its signs are +,−,+. On separating the two uses of r, the first two columns lie in the first argument of the root, the third in the second. Both arguments mention A. The sum of the columns is one, as is the weight at the sole A transfer. Merely counting occupied positions would give two with sharing or three after separation.

A gate of an earlier activation can still contain many columns in the **same actual child**. Such a gate can join columns even without a choice of positive count at that activation. Also a single column occurs along its ancestry and can join otherwise independent choice components. Thus the new components need not each have a shallowest activation with **directed** paths to all the others. Starting the game only after an earlier opening would allow its type predicate to depend on B through the program translation. These are obstacles to a direct iteration of (2) through several nested but detached groups.

### Checks and status

On 4a0e250 plus these changes, Python 3.13.13, `python3 -B experiments/global-projection/attachments.py` (SHA-256 `930ec982478067054553d4b3c91ffa06ca4dc09890ccd588bf1114616e899a03`) passed 22 checks with 1,296 cached contractions against 20,000. The column program checks the two sides with **disjoint sets of maps**. It compares the full result with the open term using their composite, checks the merged identity and fails after changing the last map. This was run on the repeated example, a single transfer and the example with separate argument positions. The addresses were (0),(0,1),(0) and then (0),(0,1),(1). Only the two uses of r were separated in that test. An initial version left the old default variable at the wrong type in the translation. The corrected implementation supplies b[O*] for it. The uniform translation preserved recovery and iteration on the actual Joint and Binary terms. The four ordinary iterator tests on O from [the continuation calculation](global-cps.md) still passed.

Independent reviewers checked the terminal counterexample, uniform translation, selective arguments, separate assignments, the map pairing and Ramsey shift, and the allocation of distinct addresses. The implementation needs the maps even on a compound operand, where it sends mⱼ(b[Bⱼ₋₁]) on the public side. Only at the identity interpretation does this become the default. The general statements are ordinary proofs, with no kernel verification. The tests do not implement general unrolling or test the semantic games.

**Open.** Can we follow a single actual occurrence of the input term through the separated argument copies and control how many earlier gates can bring otherwise separate columns together? An unbounded sequence of independent calls on one public choice would not by itself answer TLCA 17.
