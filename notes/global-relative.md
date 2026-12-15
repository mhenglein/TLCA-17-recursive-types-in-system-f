# Measuring just the choices which depend on a fresh variable

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721444562) · local 512081d5ad53e004d1fb3cb3dd1389cf47cfc1aa, main c0528d5.

## Route

The [finite unfolding](global-unfolding.md) can leave both a large closed component and an abstract leaf type. In a test of the actual [argument list](global-projection.md#an-open-inverse-to-the-entire-argument-list), a type variable supplied late to an unknown carrier can vary independently of all earlier closed components. Try to measure only the choices that can depend on this variable. The aim is to prevent a high-complexity but unrelated subtree, including an arbitrary type operand supplied before the variable was available, from paying for the transmission. The target remains exclusion at all closed T for a fixed positive body such as H or Z.

First falsification test. The discarded closed components can already use all the special menus chosen for the lower bound. Inserting their full predicates into a menu as oracles for the universal formula would therefore be circular. Instead leave a free input with signed data. Load the oracles there **after** fixing the menus. Check whether extra type slots can relay the data. Try also the unmodified free continuation in the finite calculation. Pivot on the exploration limit if the same gap persists.

## A relative rank

Use the [group graph](global-dependence.md#a-finite-graph-of-choices) of a type U with a specified free variable X. Add a source X with an edge to each group for which X occurs free in an assigned child. Retain just the groups reachable from this source. Count signs only at the groups, keeping the signs from U. Write r⁺ₓ(U), r⁻ₓ(U) for the two greatest run counts in this induced graph. Paths may start anywhere in the retained graph, including after the first edge. Other free type variables can be held fixed. For several sources use the union of their reachable groups.

**Relative upper bound.** With the [first-order menus](global-dependence.md#a-finite-graph-of-choices) already fixed, hold all free graph codes fixed and all free predicates except X fixed. For each U there is a fixed predicate B on G such that, relative to B and the input X, membership has the same upper bounds as before with r in place of d. In particular if r⁺ₓ(U)<k it is Σ[k] with these parameters. The negative case gives Π[k]. If neither count is positive the test is first order relative to these parameters. This is uniform in X and likewise works for several free sources.

Use the factored formula from the [upper bound](global-dependence.md#upper-bound). A discarded group has no incoming edge from a retained group, nor a direct occurrence of X. In its whole subformula there can be no reachable descendant. Indeed the first edge of a path crossing into such a subformula would exhibit a free predicate there from a reachable group, or X itself. Take each outermost discarded subformula. No predicate bound by any remaining group occurs free there. With the fixed parameters it has an ordinary truth value for each tuple of its graph variables, including the surrounding labels. Put those truth sets in separate sections of B, and include the other fixed predicate parameters too. These are arbitrary sets in the metatheory. No uniform definition of them in the original language is needed. Replace each discarded subformula by a query to B. Extraction of the remaining groups is unchanged. Keeping only groups that mention X directly would be inadequate.

### A lower bound against an oracle chosen later

For any path of k>0 runs in the retained graph of U starting positive, choose menus, codes, and values of the other free predicates. They can be chosen so that **for every** predicate B on G there is an X_B first order relative to B for which membership in U receives graph reductions of all Π[k] predicates relative to B. It is therefore outside Σ[k] even with B and graph parameters. For negative start interchange the classes. Give all free variables unrestricted tags. This asserts no sharpness at a predetermined X.

Here are the modifications to the [path construction](global-dependence.md#following-a-path). Take a path from X up to the first group of interest, then follow the chosen path. In addition to the ordinary data rows carry one special row, the oracle, throughout. In X_B supply the signed pins and all required programmable record decisions for this row B. The other free candidates have fixed programmable tables. Use the first edge from X to compare the entire oracle row in a common child. Copy it across each group by its internal links and from group to group by the succeeding edges. The earlier groups up to the chosen start have **only** this row, hence no free choice once agreement holds. The data rows start at the chosen group. Skipped spines and forced choices still transmit the ordinary negations and hence the stated signs.

In the final satisfaction table add the atomic clause for one oracle symbol, reading the stored oracle row. The menu definition checks this clause with the candidate's own data. It mentions no actual B. The signed records at X_B are first order relative to B. Their comparison templates are fixed graphs, their tests use B on the appropriate fields, and other prescribed decisions use fixed graph parameters and first-order comparisons. Thus the assignment of X does not insert a new predicate quantifier. The same diagonal now works in the language with this extra symbol. In particular the oracle can include the discarded truth sets of a second type computed in the very same policy. The order is to choose all templates and menus, form the discarded truth sets, and only then supply X_B.

For example H(X) has both groups of its initial two runs reachable from X. The occurrence in the first map reaches the outer group through its handler and the inner group through the first map's own domain in that handler. On replacing X there by a closed type the absolute depths can stay unchanged while all relative counts vanish. At ∀Z.Z→X the result occurrence is outside the Z group. The relative counts vanish again, although X can certainly affect membership.

## At the single surviving application

**Corrected 15 December.** The original application at local `f778b7e` ([checkpoint](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721650726)) omitted a source of dependence in both signs. See the [counterexample and dependency check](#a-small-image-can-activate-an-old-group) below.

Use the [open domain test](global-projection.md#what-the-inverse-has-to-preserve-before-type-substitution) of a split H(T) ≤ T, with the local binders Δ, right inverse ρ and selected type variables identified with the fresh type slots of the unknown T and the hidden index. The same argument applies to any such open retraction of lists. Choose one selected variable X and one input term of type U. Set all other inputs to bottom. Give the other selected predicates the fixed tables of the lower test. The test of this one input x is equivalent to

    ∃R. every Δ term supplied by ρ passes at its domain under X,R,

where R ranges over the nonselected type variables, and all graph parameters and type codes are fixed. The values being tested are graph operations of x alone. At the canonical choices R the equivalence still holds, by typing in both directions and the open identity.

**Two ways a dependence can get through.** Suppose r⁺ₓ(U)=k>0. Mark a nonselected type variable L as large when its actual type image ρL satisfies

    max(r⁺ₓ(ρL),r⁻ₓ(ρL)) ≥ k.

Call a variable mixed if it occurs with both signs in the Δ term domains. Among large variables keep as unknowns only the mixed ones. Join term positions sharing such a variable in opposite signs. Retain components meeting this input, meaning that its name occurs free in a supplying term. In the retained components at least one of the following must happen.

1. A Δ domain has a positive-start path of at least k runs reachable before replacement from X **or from a small mixed variable whose image mentions X**.
2. A Δ domain has such a path reachable from **one of the retained large variables** L before replacement. Thus the same L must already have k runs of either initial sign depending on X in the opposite substitution, and both signs of L occur in this component.

In particular an arbitrarily large type supplied before X is available cannot by itself account for the second alternative. An occurrence of X just at a terminal leaf of the image with no dependency links can still matter in the first alternative.

**Proof.** Fix every small mixed variable to its canonical predicate, obtained by substituting its actual type expression in all the affected domains. This preserves both directions since the canonical witness works on every passing input. Put all nonselected variables with only one sign at their favorable extreme. Their tags are unrestricted since all actual compound operands in this calculation are fixed before choosing the width. Apply variance and use the unchanged converse of the domain test. Now discard the other components, which have witnesses from the all-bottom input at each X. The remaining unknowns are independent between components. Those with both signs really do have all their occurrences in the same component.

If the two alternatives both fail, count the positive runs in each remaining domain with sources X, all remaining unknowns and the indicated small mixed variables. Inserting the actual images of small variables introduces no edges across the graft, by capture avoidance as in the [slot calculation](global-cps.md#one-argument-with-two-separate-lower-bounds). Their own counts from X are below k in both signs. Occurrence of X in such an image can activate a group of the original domain when the image lies in a child assigned to that group. Such a group was already reached from the small variable before replacement. No other old group acquires a direct edge from X. Extreme predicates are first order constants. No path of k positive-start runs can be reachable from the sources in any domain. Use the relative upper bound with one oracle B for the finite family of discarded truth sets, independent of all these sources. The initial existential over the remaining predicates preserves Σ[k]. Give X the value X_B from the lower test of U. Now the displayed equivalence puts that complete predicate in Σ[k] relative to B, a contradiction.

When there are **no remaining unknowns**, the dual statement follows for a negative-start path by the same argument with the classes interchanged. More explicitly, for a negative challenge of length k use that k for the large-variable threshold and require no mixed large variable in a retained component. Discarded components can still have mixed large variables. Independent review checked the repair and this qualification. With unrestricted existential choices one cannot simply interchange the classes.

### A small image can activate an old group

Independent review found the following counterexample to the original first alternative, which counted only X directly. With S(L)=∀A.(L→A)→A and U=S(X), take an extra type variable L and the domains h:S(L), g:L→X. For open x:U use

    ρL = (X→X)→X
    ρg = λl.l id
    ρh = ΛA.λk.x[A] (λa.k (λf.a)).

The observing term ΛA.λk.h[A] (λl.k(g l)) returns x by βη after ρ. Here r⁺ₓ(U)=1, both depths of ρL vanish and there is no group reached from X in either original domain. The old A in S(L) is reached from L. The first alternative now counts it. This also shows why merely testing that no dependency edge connects two groups across a graft is insufficient.

The dual countertest uses U=S(X)→X and domains h:S(L)→X and g:X→L. Write S(f) for mapping by f under the continuation. Use the same image for L, g(a)=λf.a and h(s)=x(S(λl.l id) s). Then λs.h(S(g) s) returns x. Again only the occurrence of L activates the necessary group.

At local 58f89a8 plus this repair, Python 3.13.13, `python3 -B experiments/global-projection/activation.py` (SHA-256 `cb570c888e2e843cf2ad42d23448acd0dc3c948f3febedfcbb95eb102785277b`) checked both open equations with 20 cached contractions. For every host through seven nodes with only L allowed free and every image through five nodes with only X allowed free, it compared the relative pair on substitution with the maximum of the following pairs. Take the old pair from L if X occurs in the image, zero otherwise, and also the image pair once per occurrence sign of L, swapping signs on negative occurrences. All 36,936 comparisons agreed. In 1,258 cases a zero-rank image gave a positive maximum after substitution.

The relative upper and lower bounds above use the graph of the actual type. They do not use the erroneous alternative. The [two-view](global-interfaces.md) and [menu](global-menu-game.md) tests treat all live public predicates as possible sources, and the [field estimate](global-crossings.md#arbitrarily-costly-private-types-in-a-mixed-case) already allows the old Z group one run. The absolute record estimates count all old groups. The calculation below uses no rank premise.

## Keeping the whole payload in the finite unfolding

Here is a separate way to keep dependence on a free input. In [the finite unfolding](global-unfolding.md#arbitrary-carriers-with-values-arriving-in-the-other-direction) the pure input made it possible to abstract every leading type operand, at the cost of losing the rest of the open equation. One can keep the **entire** computation at a cost of at most one distinguished index. This applies equally to Z and H. For either body use its own split and write p[Y] f for the required answer. In the H case f is the entire fresh handler variable. Take the [single list](global-projection.md#isolating-a-single-use-of-the-encoder) with independent parameters supplied from b:O.

Run the symbolic normalization (8) with p untouched. Under the identity specialization its normal result N gives p[Y] f by βη. The only possibilities are

    p[Y] G                         or
    vⱼ (p[Qⱼ] G)      with Wⱼ=Y.                             (10)

Indeed a head k or u cannot return Y. At an applied v peel the neutral argument to an ordinary head as in [the traversal](global-unfolding.md#why-the-symbolic-calculation-reaches-the-actual-answer). That head and all its eliminations, including the further ones after peeling, survive substitution. At atomic Y there are no outer introductions to shorten. The surviving head must be p with just its one type and one term operand. In particular an ordinary subterm giving Qⱼ at the innermost peeled argument must be p[Qⱼ] G. A second v would require further eliminations, since Wⱼ is independent of the other Q. The same reasoning gives p[Y] G in the absence of a v.

In the first case G itself is convertible to f by ordinary βη. Apply the traversal starting at the Q-free expected type of G, whose specialization has short form f with no type operand. The full symbolic answer therefore admits the previous replay. It gives a retraction of **Z(T)** or **H(T)**, as applicable, into type (9) instead of just T.

In the second case leave just Aⱼ at Y. More precisely set Qⱼ=Y, set both maps there to identity, and for every kₛ ending at this index supply hₛ after transport on its argument list, still using the other maps. Keep literal identities in all structural maps at this coordinate. Every step already taken now simulates by β steps or the remaining rules. For rules at other indices define them with these same literal identities. The term reached has the exposed head p[Y]. Normalize the argument further under the remaining rules. These still terminate by the direct simulation. The head stays fixed, so the argument has short form f after specializing the rest and the traversal applies to it. No second index can escape.

Thus in the second case use (9) with the following changes.

* Include an initial ∀Y. Put Pₙ,ⱼ=Y throughout, with all transports and changes of level there identity.
* Treat K slots ending at j as additional D slots, transporting their fields with the same maps. A result at j is just Y.
* At the other indices use the original finite construction, keeping leaves only for second-rule uses at those indices.

The encoder first abstracts Y and the indicated X and argument slots. The decoder at Y,f supplies the original W choices at the leaf variables and the transported slot arguments. In both cases (10) it obtains p[Y] f for arbitrary p. The arguments on the encoder side remain independent of f. This construction neither bounds the number of leaf indices by one nor identifies a syntax retraction of the entire new type back into T.

**What is stronger here?** As a bare existence statement Z(T) ≤ (9) follows already by composing a split with the retraction of T, likewise for H. That composite would apply E to a pure payload carrying the encoded value E p. The calculation here uses **E p itself** at the finite operands. It avoids the intervening pure payload and second application of E. Its cost in the second case is one distinguished index.

## Exchanging the distinguished answer for extra handlers

For Z one can remove the last distinguished index in this direct computation at the expense of changing the carrier. Use the [extra argument translation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/c0528d54cdfe4ccf6264b2d40a42c41dff63802a/notes/global-one-map.md#carry-an-extra-argument-through-1) with

    M(A) = Z(A)→A             m(A) = λq:Z(A).q[A] id.

Write L⁺ for the translated type, so (∀A.L)⁺=∀A.M(A)→L⁺, with arrows translated on both sides. Insert M raw. Put U=T⁺.

**Claim.** From a split Z(T) ≤ T one obtains a direct encoding of Z(U) into (9) formed for U with no distinguished answer variable. It applies the translated E once to (11) below, with a left inverse on the free payload. This is still an auxiliary-context result. The new leading slots M(A) are handlers with a single positive field Z(A).

### Translating the symbolic computation

After each type abstraction bind the extra M argument. At a variable instance pass that variable's extra argument. At a compound instance L pass m(L⁺). Type substitution with simultaneous substitution of the extra argument commutes with translation. A compound operand remains compound and m is uniform. For a variable operand the claim is precisely the extra substitution. Term substitution commutes as well. Thus the four βη rules are preserved, with type η also using term η.

Use the original normalization at free p:Z(T) in (10), before making any index exceptional. In the second case normalize **also**

    vⱼ (G z)       at fresh z:T

with the same rules (8). Indeed G:T→Qⱼ and after identity specialization this expression is convertible to f z. It therefore gives f z by the traversal for the target without type operands.

Translate those finite symbolic computations. At Y use m(Y), and at each Qᵢ use a new variable lᵢ:M(Qᵢ). Use Wᵢ⁺ and the corresponding translations of h,τ, with v,u,k at the translated types. Each old handler list acquires precisely the extra term arguments for its local type slots. The transported maps commute with translation up to βη. At a local universal, transporting the new M argument leaves it unchanged since its only type variable is that local binder. Check this before opening that binder at any type involving Q. Instantiating and reabstracting therefore supplies the very same extra argument to the transported function. At arrows use precomposition and postcomposition. At variables both descriptions have the same map. This also proves the list assertion by reading the slots in order.

Supply f′:U→Y for the translated f and for the translated p supply the following term, with p′:Z(U) free.

    ΛA. λd:M(A). λt:U→A. d (ΛB.λg:A→B. p′[B] (λx:U.g(t x))).   (11)

The leading lᵢ are exactly the new handler slots of U. Use h=m(Wᵢ⁺) for each of them on the decoder side. Rule (8) at this slot, followed by ordinary conversion, gives

    vᵢ (lᵢ q) = q[Wᵢ⁺] vᵢ.

In the first case of (10), (11) receives m(Y) and gives p′[Y] f′ by conversion. In the second case (11) receives lⱼ. Applying the displayed rule at the head with Wⱼ⁺=Y now gives

    p′[Y] (λx:U.vⱼ (G′ x)),

where G′ denotes the translated argument with those supplies. The second symbolic computation gives f′ x in that body. The answer is again p′[Y] f′.

Use the [finite replay](global-unfolding.md#mixed-replay) with n covering both original computations and the one extra handler step. Assign the remaining depths to individual occurrences along the oriented β and (8) computations before translating. On translating a β step use its simultaneous substitution equality. On translating a handler step use the structural map identity above on the actual list, with the new map occurrences at depth one lower. In particular the extra step at slot j and depth i yields q[Wⱼ⁺] applied to the j-th map at depth i−1. No equalities between old occurrences at different depths are required. The final βη comparisons to f or f z are on expressions free of all symbolic maps. This gives the claimed encoding. Independent review checked both the original two cases and the translation and pointed out the distinction between direct unfolding and the bare composite.

## Checks and boundary

The [probe](../experiments/global-projection/relative.py) uses the nonrecursive identity split at Z(O) for the exceptional case. Its symbolic result before leaving the answer index alone is v(p[Q] k). The translated type of O is S=∀A.M(A)→A. The two new branches store a Z field or an S value. In the actual two-layer encoding the assignment to the answer slot and both handlers of the translated encoder are independent of Y,f. Decoding gives p[Y] f at a free p:Z(S). A one-layer replay instead has a different normal form. This example tests the distinction from applying the original free p at the type of a layer and then projecting.

On Python 3.13.13 at 512081d plus these additions, `python3 -B experiments/global-projection/relative.py` (SHA-256 `1171167c1c36b4886b6c2c08de7482dcbce3853c081fb1923699403f7103131f`) passed three typed term comparisons with 78 cached contractions. It checked fourteen depth examples, including a detached F₆(O), and 2,411 types up to eight nodes with one allowed free variable. On the induced group graph it compares the path counts with an exhaustive search for alternating prefixes, checks domination by the absolute counts, and checks zero when the variable is absent. It does not search through predicates. Independent review checked the order of the oracle argument and the transmission of that row along an attachment prefix. The results in the text are ordinary arguments.

The original problem remains **open**. One private type of unlimited size chosen independently of X cannot supply an X-dependent path in the list test. An additional mixed variable can still transmit a choice or activate an existing group. In (9) a returned private value can likewise keep an abstract leaf variable. The next question is whether one can expose the actual generation of that value at the inner callback, without losing the direct use of the open payload.

**Enumeration update, 15 December.** The [correction to binder names](global-dependence.md#correction-to-the-finite-enumeration-15-december) affects 15 absolute depth pairs used for comparison in this probe. All 2,411 relative pairs were unchanged. The corrected rerun again passed the exhaustive comparisons and the three typed comparisons.
