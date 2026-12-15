# What survives at equal height?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7727958365) · local a217e13c9b38fe2e9602c2d3d0196b95eb57699b, main 2a8c5d0.

## Route

For a split Z(S) ≤ S a longest [dependency path](global-pass-parents.md#a-path-bound-without-collapsing-repeated-signs) must survive off the leading spine. Its last group of maximal width already has a bijection with a group of the same width. Ask whether this can be lifted to earlier groups and their domains, respecting the **same** activations on an entire branch. Try to falsify uniqueness by duplicating transfers, adding free earlier inputs and using spines with repeated signs. Then check whether any detached component can serve both its own identity and the preceding calls of a split. Test against the two readers, independent review and repository checks. Seek a global contradiction or a construction. Pivot at the exploration limit.

## What the last activation must test

Work under the assumptions of the [tight length case](global-pass-parents.md#tight-length) for Z(S) ≤ T. The two heights are equal. Fix a longest source path with final group G of sign s on a spine a. Assume no target group at the end of a path of this length off the leading spine, **with this sign**, has more variables than G. The proof of the width bound only needs this sign since the final selected component has positive count. The component therefore consists of one public activation with a corresponding group H, the same width as G, and one odd transfer for each member of G giving a bijection to H. The component here is taken on the single last pass a. All old predicates before that pass have their canonical values.

A gate is incident when a slot of this component occurs free in the public domain of the gate. Such a gate can have **no other predicate inputs from this pass** apart from H. They would be in the same component, already exhausted by the transfers. This concerns the whole actual declaration including inherited positions. There can still be internal quantification in the domain test.

Call an incident gate positive when the establishment player at a supplies the term. This is a conjunctive test in the winning formula. Consider one input graph x at a term domain U of a mentioning G, with bottom at the other inputs. Vary the predicates for G, keeping all graphs, codes, earlier predicates and other parameters fixed. Use the [same public game](global-pass-parents.md#the-game-at-b). Suppose the graph passes at **at least one** such tuple of predicates.

**Claim.** The set of tuples at which x passes at U is exactly the intersection of the passage tests of the positive incident gates at that tuple of pins.

When x passes, use canonical assignments on both sides with this tuple on every corresponding transfer. All the gates pass by ordinary typing. In particular the positive incident tests hold. The other incident gates also pass before negation. Every incident truth value is independent of all other pins and played choices, by the component observation.

Fix a passing tuple v and a failing tuple w. On the path of each member of G assign its v predicate strictly before the selected edge, and its w predicate strictly after it. Use v on all the selected edges in the forward game, w there in the backward game. All other paths keep fixed assignments. The selected positions are odd. The [forward and backward equalities](global-pass-parents.md#a-game-on-the-whole-segment) therefore hold. The first game is won and the second lost.

The only gates affected are incident ones. All of them passed before negation in the first game, by the uniform comparison at v. Thus a negated test cannot change the formula from true to false. The remaining game operations preserve order, including the quantifiers over unpinned choices with their fixed ranges. Some positive incident test fails at w. This proves the claim. An input with no passing instance is outside the assertion.

### Signed occurrences in one argument

Choose the [simultaneous test](global-projection.md#all-signs-of-one-input-must-coexist) at U. For each free variable choose three nested predicates at a fixed code. The graph fails at the middle tuple. It passes on changing just one variable up if it occurs positively in U, or down if it occurs negatively. Signs here start at U. The graph and policy are fixed. This includes variables on earlier external spines. All local variables free in U belong to G since they share this child.

At middle the required passing alternative exists by changing one local predicate. Take a positive incident gate failing at middle as in the claim. At every favorable single change this **same** gate must pass by uniform canonical typing. When changing an earlier variable, keep the raw graph arguments unchanged and evaluate the earlier commitments at the changed predicates. In particular the effective gate test is the written domain with those earlier actual type operands substituted. No new variable of G was available at formation of the earlier operands.

By variance, every sign of every free variable of U occurs together in this one gate's domain after the earlier substitutions and identification of H with G. A missing positive sign would make passage at high imply passage at middle. A missing negative sign would do the same from low. This statement is about the actual substituted types for older variables. It does not assert that a particular older variable was itself sent bare. The gate also needs x, since on all-bottom inputs at middle it passes.

For G the result is purely about the written type. A positive incident gate is either on the selected activation itself or at **even** arrow distance below it. Supply reverses at each term domain and the odd transfer was supplied by the establishment player. The signs in that gate's argument agree with its occurrences in the containing immediate domain of the selected activation. Thus each signed set at one child of G occurs together in some child of H under **the same bijection**. Multiple source children can use the same target child.

For a group take the downward closure of the family of these signed sets of its own variables, ignoring children that mention none of them. For a self split, among longest paths choose maximal final width for its sign, then largest size of this downward closure. The target of the bijection has no larger size and contains the image. The two downward closures must be identical up to renaming. In particular every maximal signed set is preserved exactly. This conclusion allows repeated children.

### Two failures of the separate-sign test to detect a loss

Write O=∀B.B and let

    D = ∀Y.Y→(Y→O)→Y
    S = ∀X.(X→X)→(D→O)→X.

The height is one. After deleting the leading group a positive Y at D offers both signs in domains, but no one domain has both. Thus Z(S) cannot split into S. Counting signs separately misses the obstruction. In a two-variable example let

    U = ∀X Y.(X→Y)→((X→O)→Y)→X
    V = ∀X Y.(X→Y)→X→Y→X.

At Z(U) ≤ Z(V) again the separate signs are available. There is no domain offering both variables positively. There is no such split.

## Why the earlier width can decrease

Trying to repeat the last-group argument earlier fails. Here is an unbounded counterexample **without defaults**. For n≥1 use a vector X of n types and write

    K(X) = ∀Y.(Y→X₁)→…→(Y→Xₙ)→Y→X₁
    S    = ∀X.X₁→…→Xₙ→K(X)→X₁
    L(B) = ∀X.X₁→…→Xₙ→(X₁→B)→(B→X₁)→…→(Xₙ→B)→(B→Xₙ)→B
    T    = ∀B.K(B,…,B)→(L(B)→B)→B.

There is a closed split S ≤ T, hence also Z(S) ≤ Z(T). The heights of S and T are two. The first group of S has width n via the K field. The last group has width one. Every group of T has width one. In L the binders are on a single spine but in different groups. They meet only the earlier B, never each other in one child.

For z:S set

    e z [B] k r = r (ΛX.λx₁…xₙ u₁ l₁…uₙ lₙ.
                         u₁ (z[X] x₁…xₙ k′))
    k′[Y] f₁…fₙ y = l₁ (k[Y] (u₁ ∘ f₁)…(uₙ ∘ fₙ) y).

For d t [X] x₁…xₙ h take B the Church product of the Xⱼ. Let lⱼ project position j and uⱼ replace just position j in the tuple of the x's by its argument. Use

    k[Y] g₁…gₙ y = u₁ (h[Y] (l₁ ∘ g₁)…(lₙ ∘ gₙ) y)
    r a = a[X] x₁…xₙ u₁ l₁…uₙ lₙ
    d t [X] x₁…xₙ h = l₁ (t[B] k r).

By lⱼ(uⱼ v)=v the inserted k′ reduces to h by βη. The outermost l₁ cancels u₁ on the result, giving z by η. No law on an arbitrary tuple is used. The fresh X names really are passed separately on the L branch. The last Y arrives on the K branch with **only the single product choice** as its earlier public index in T. All X dependencies have been transported by that one type. Dropping the final update loses a callback argument when n>1 and loses the outer result for n=1.

## Checks and limits

On local a217e13 plus these additions with Python 3.13.13, `python3 -B experiments/global-projection/pass_width.py` (SHA-256 `8210ca800d27972ff4ffa2cd8dc88ede083d3032dfce08175a4272b2cd40eb26`) passed 14 typed checks with 829 cached contractions, including Joint and Binary. For n=1,2,3,6 it checks the lifted equation and failure on dropping the update. The public traversal finds precisely the links from the product assignment to each X transfer and to Y. The largest run took 426 steps. Limits were 20,000 cached contractions and 50,000 traversal steps.

The Boolean calculation checked 1,364 patterns through five tests. It checks only the direction of the Boolean implication. Among 10,180 closed types through ten nodes, after 9,578 failures of height, sign or width, separate signed occurrences reject another 389 and joint occurrence rejects no additional case at this size. There are 213 survivors of these tests. The larger joint examples were checked separately. All 10,180 identity controls with target Z(S) pass. Passing these tests alone has no sufficiency interpretation.

Independent review checked the gate comparison, favorable perturbations and earlier substituted signs. A separate readback checked the compression, examples and finite tests. These are ordinary proofs using the earlier game. The original problem is **open**. Is there a resource measuring the ability of a detached last group to receive live arguments beyond the signs, without falsely forbidding the sharing of one older product choice?
