# Restoring one deleted test on a hidden type

14 December 2026 · 17-ARBITRARY · A115 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7699125577) · base c336cc6d40354e456f8f06522bee8bc18f7b852c

## Route before implementation

The [countable construction and its limit](simultaneous-retractions.md) concern individual encoders. Seek a constraint on **every carrier** admitting the full law. First use the H split of C100 and aim for a proof covering every encoder at the new T of C110, even ones that do not use maps in the proposed way. Second, put the very same test into a positive body, so that its image under the hypothetical constructor provides an outsider at an arbitrary carrier. Verify both steps against recovery plus iteration. The second step should give more than another fixed exclusion.

### Two predicates on one argument

Combine the [upper interpretation](../formal/FrontierResearch/Layered/Policy.lean) and [refined lower test](../formal/FrontierResearch/AllPredicates/Refine.lean). Every argument consumed by the upper graph consists of one lower graph subject to both ordinary and refined typing, plus an upper graph subject to upper typing. Each universal choice consists of a closed structural label, numerical tag i, a primary type description d giving the predicate D = name(d), a refinement C on the same lower graph and a separate upper predicate Q. Require D = C at i = 2 only. All choices at zero must be allowed, as every compound substitution takes this numerical tag. Ordinary and refined typing quantify over their own, fixed choices. Only the upper quantification varies.

For each d put L = name(large d) = D → Trees where Trees is the accessible tree candidate of C069. At the private stamp for d with i = 1, allow primary L, arbitrary refinement and an upper answer omitting just one lower handler r. Form the smaller policy by requiring the refinement to miss a closed member of L at this stamp. All other stamps retain their original tests. Fix an additional numerical tag for the selection among the outsiders.

Use the exact V, K, N of C110. Try

    r[X] t u p = t(p[0] ⊥)[2] id id.

At primary and refinement both L this passes K. When z belongs to L and misses the refinement, take t constant returning v[B] f g = g z at tag 2 and bottom elsewhere. This passes the ordinary test and the refined one because the two targets agree at tag 2. Taking u,p bottom should show r fails. The upper probe z_d at the stamp for d simply returns the lower handler. It should fail N under the original policy and pass under the smaller policy.

### Put the failing observation outside the encoder

Consider the upper request h[A] s = s[b] id ⊥ ⊥ of H(N) with lower graph bottom. At b allow options with upper predicate {⊥,z_d}, one per d. All lower arguments supplied by the request are bottom. Initially h fails, witnessed by a handler recording the numerical tag and upper arguments. Under *any* of the reductions h passes. An open split reflects failure and preserves passing on this input, since the graph interpretation of both terms is unchanged. Hence a single graph at N would fail initially and pass every reduction.

Fix one failing outer choice A and lower and upper K arguments of that graph. Choose d equal to the primary description of A. This choice remains available since d differs from large d. The lower arguments are unchanged. To carry the upper handler from the old to the new policy, restore a V(A) test deleted at the stamp for d by taking the refinement to contain just bottom and the image of the supplied lower g from D into L on closed members. This is proper by the diagonal x ↦ grow(g x x). Check both directions for f,g and both lower predicates. For P(X) preserve one supplied argument by a small refinement. These two restorations should suffice for K and give a contradiction for arbitrary encoders.

### Move to arbitrary carriers

Try the positive body G(U) = ∀A.(∀X.(X→U)→A)→K(A)→A. Verify an open split from the precise full law by ignoring recursion and postcomposing the first map. Inside G(T), one probe ignores the selector and projects the lower K argument. Map it through the encoder. This gives graph outsiders at *any* T for use in a second request applying the selector to identity. Avoid a circular definition by fixing the raw graph of each probe independently of all membership predicates. Test whether every failed observation at T must require the entire omitted refinement even after fixing its outer arguments. Seek a general restriction on how a finite type can achieve that, including dependencies on types from intervening universal choices. A carrier capable of this transfer remains a gap in any global exclusion.

## Revision before implementing the probes

There is a simpler route that keeps **H** at both stages. The shared interpretation and split equivalence are in place. Replace r by

    raise(y) = λx.grow(y x)
    r[X] j u p = raise(u ⊥).

At L = name(large d) this passes the ordinary and refined tests with the exact pair (L,L) for **both** K and the H handler. It fails whenever some closed y in both tests has raise(y) outside the refinement. Use u constantly y. Thus allow exactly the full refinement or ones with such a breach, and drop the full one. To restore the test for a given g choose y(x) = g x x and remove only raise(y) from L. It differs from y and bottom, and cannot be any g x for x in D by the same diagonal. This also works for preserving one specified lower argument via constant g. No synchronization at 2 is needed for this probe.

Use the very same upper probe returning the lower handler at H(T). This avoids the extra field of G altogether. The alternative route above is retained to mark the change. The restriction is still on the possible **types**, via which observations can be restored. Check for counterexamples with a second freely chosen primary or with lower arguments that can themselves perform raise.

## Result

All claims in this section are checked in Lean. The proof at N handles any encoder and uses only the H split. It therefore covers the original E, the modification in C110 and any two closed programs purporting to give the split there.

### Which tests are available

Use [Policy](../formal/FrontierResearch/HiddenRefinement/Policy.lean) with [Menus](../formal/FrontierResearch/HiddenRefinement/Menus.lean). The primary predicate D is always the ordinary interpretation of a finite description d with free variables interpreted by the accessible tree predicate. Every compound has such a description by substitution. The refinement need not be a subset. An arrow at the refined level takes only inputs passing both lower tests. A universal at that level ranges over all primary and refined predicates containing bottom, with equality required when the tag is 2. In particular that test does not depend on the upper policy.

Write S for any predicate on descriptions and Z for any family of graphs indexed by descriptions. The upper choices are as follows. Each has a closed structural label and a numerical tag, primary description, refinement and upper predicate.

* At 0 allow all choices. This suffices for arbitrary compound operands, including quantified operands. At 2 require the lower predicates to agree.
* At 1 permit only the injective structural stamp of some d, with primary description large d and upper predicate excluding exactly the graph r above. A refinement with a breach is always allowed. The exact refinement L is also allowed if d is outside S.
* At 3 allow the upper options {⊥,Z(i)}. Fix the lower description at the tree variable and refinement at bottom-only. Elsewhere leave choices unrestricted.

An earlier version also allowed arbitrary refinements at 1 before deletion. That would lose the premise that the deleted refinement already contained every ordinary argument. The final test removes just the exact one. The lower r is closed and nonbottom. The primary at the deleted option and at every replacement is the same. All existential membership and nonmembership statements concern closed graphs wherever used in arrow tests.

### Exact effect on any carrier

Let J(S,Z) be upper membership at a closed type T. [Typing and conversion](../formal/FrontierResearch/HiddenRefinement/Typing.lean) give an equivalence under any open split. For any upper graph h in the input and bottom in the lower slot, evaluate the encoder on this pair. The upper result passes at T exactly when h passes at H(T). For the reverse implication the decoder receives the **actual** lower output of the encoder. That output passes both lower tests by typing. The open equation holds on this input by raw conversion even if h fails.

In [Amplify](../formal/FrontierResearch/HiddenRefinement/Amplify.lean) let y(d) be the upper encoding of the probe at stamp d. It returns the lower handler there at tag 1, bottom everywhere else. The exact option can reject that probe using r as lower handler and bottom as upper. Each breach prevents this because r would fail its refined test on the constant recursive map. Thus

    J(S,Z)(y(d))  ⇔  S(d).

For w use the upper encoding of the [selection request](../formal/FrontierResearch/HiddenRefinement/Select.lean), which takes the identity as upper first map and bottom for every other term argument. At the numerical tag 3, success is equivalent to some option being carried into J by identity. To prove necessity the handler records the numerical tag and all upper arguments and the answer omits exactly the actual record. The exclusion concerns tag 3 even if the same structural label is also available at zero. For any reindexing f, set Z(i) = y(f(i)). Then

    J(S,Z)(w)  ⇔  ∃i. S(f(i)).

The same graphs work for all S, and w is independent of f. With f identity this is failure at the full policy (S empty) and success after any one deletion (S a singleton). The method used H alone, including the true first map. Its assumption follows from the exact full law by C100.

### Why the new recovery and iteration package is excluded

Call T localized here if for every family Z, a closed graph passing after each single deletion passes under the full policy. The result above precludes this at any T with the split. At C110's N take an arbitrary outer test, including its primary description d. It remains in the policy deleting the exact option at the stamp d, since d and large d are syntactically different. In the [transfer proof](../formal/FrontierResearch/HiddenRefinement/Restore.lean) the lower handler tests do not change. An upper handler valid in the original policy stays valid after the deletion. Every X choice it then faces is still an old choice. The reader input can be restored to the original test by retaining its single lower argument. The V(A) input can be restored by retaining the entire image of the lower A→B map. The opposite map was tested originally on all primary values since the missing refinement at B was exact. Its upper test can therefore be reused too. The upper predicate at B stays the same. The outer test now follows from the single-deletion hypothesis. This proves localization and excludes the split.

The [diagonal](../formal/FrontierResearch/HiddenRefinement/Breach.lean) uses no assumption on the order of d. For every ordinary g:D→L the function y(x)=g x x belongs to L. If raise(y) were g x at a closed x in D, y x would equal grow(y x), impossible for an accessible tree. In particular the upper test can retain even the values of g on primary inputs failing the refinement at A.

### Limits

[Controls](../formal/FrontierResearch/HiddenRefinement/Controls.lean) includes two checks.

* In both original recovery and iteration packages the last field has shape U→(V→B)→B. The graph λp h.raise(h ⊥) passes both lower tests at the exact option and fails the refined one at **every** replacement. Thus the same restoration of the supplied arguments cannot be used there.
* For every t, H(H(t)) fails localization. Take the same probes at H(t) and use the unencoded selection request at H(H(t)). This gives exactly the displayed pattern for any f,S. It involves no split or common typed encoder.

The remaining question is whether repeatedly using the first map forces progressively more structure on **one** T. A single change of policy and these two membership patterns by themselves are insufficient.
