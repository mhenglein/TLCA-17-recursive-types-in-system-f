# Which parts of a minimal carrier must the iterates visit?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7728537468) · local feabc18d4b75bc5c0dae5eabf81665d24c5af73a, main 95fc2c8.

## Route

Take an arbitrary open split Z(S) ≤ S, allowing b:O. Minimize the number of arrows in S. Track the [actual visits in the iterated calculation](global-layer-origins.md), including repeated calls, all parent visits and case scrutinees. Try deleting entire arguments which are never visited before the last variable. To test the resulting open identity one has to recover *the whole smaller variable*, including every remaining argument. Compare this with deletion based on a single prefix, and with changing a universal slot. Then ask what can still be detached in a minimal carrier. Check reader and weak coalgebra controls, unused terms in every sign and open η. Review and test. Pivot at the exploration limit.

## A finite partial identity is enough

Let S be any finite closed type. Use the [spine addresses](global-composition.md#a-tree-for-each-fresh-type) of S, one root and one child per term argument. A universal is read on its spine. Let R be a prefix-closed set of addresses containing the root. Write S|R for the type obtained by deleting every arrow whose domain address is outside R. At that node keep the codomain, pruning it too. Preserve every remaining universal, even if it becomes vacuous.

Take **any** two System F terms e:Z(S)→S and d:S→Z(S) in a fixed context with b:O. Here Z(S)=∀A.(S→A)→A, O=∀B.B. We do not assume d e is an identity. Use the ordinary unshared head calculation of d(e p) on fresh p. Retain the crossing at the public S between the terms. Use long forms of the terms, with substitutions delayed. Ask for the following finite conditions.

1. Starting at a fresh L,f, expose p[L] with its argument, and on supplying x:S to this argument expose f with its argument J:S. These are the only two heads requested before J.
2. From J traverse the η tree of x at just the addresses of R. At each visited spine supply **all** the fresh inputs of that spine of S. Require the exact corresponding neutral head with all its type operands equal to the indicated fresh variables. Traverse each of its term arguments in R recursively with the corresponding freshly introduced variable as expected head. A term argument outside R gets no test.
3. On **all** this work, every ordinary public lookup has address in R. In particular this covers all the work before p and f, all earlier calls discarded by the program and the scrutinees of any private cases. A reference can be created or copied without a lookup. No restriction on private eliminations or type operands is made here.

Then **Z(S|R) splits into S|R**. This assertion is about an open variable, including the final inputs at all retained addresses.

### Proof

At each retained subtree define projection r to the smaller type and insertion i back. On a variable both are identity. At a universal abstract the same variable and use the corresponding map on the type application. For a kept arrow A→B put

    r(h) u = r_B(h (i_A u))       i(k) v = i_B(k (r_A v)).

For a deleted arrow put

    r(h) = r_B(h b[A])            i(k) v = i_B(k).

Then r i = id by βη and J₀=i r is the structural operation on S which acts as itself on each retained argument and supplies b[A] on each deleted argument. In particular on a full spine it instantiates the old term with the **identical types**. All this commutes with earlier type assignments. Put

    e′ = r ∘ e ∘ Z(i)        d′ = Z(r) ∘ d ∘ i,

using the usual postcomposition action of Z inside the continuation.

Compute d′(e′ q). Apart from the outer Z maps, we have the old calculation with J₀ inserted once at the public cut. At each old lookup, the term being entered is wrapped with the operation J₀ for that written subtree. Move through the entire supplied prefix. The wrapper passes all the type arguments unchanged. At a kept term argument it wraps that argument with the operation for its written domain. At a deleted one it puts the default. Beyond the prefix it leaves exactly the old pending stack. This includes instantiation of a public variable by an arbitrary compound type. The operation at the variable is identity. Private steps still run with these altered assignments. In particular a copied reference keeps the same wrapper or default whenever carried into a different environment. The next lookup can never be at a default by condition 3. This is induction on the old delayed head steps.

There is also a change at the exterior. At the first head p, the map Z(i) puts the corresponding q there with its original L and gives i(x′) to the former argument, for fresh x′:S|R. At the second head f the map Z(r) gives the new continuation the projection of its argument. Earlier private steps are stable under these substitutions since neither exterior head was entered on those steps. At a retained exterior spine the output projection supplies insertions of the new fresh arguments, and defaults for the dropped ones, to the old expression. Its required neutral is now an insertion of the corresponding new neutral. This insertion forwards exactly the retained arguments, projecting each and keeping the type operands. At no point before the required head could a dropped exterior variable have been entered. As a fresh neutral it would have survived at the head, in conflict with condition 1 or 2. Recursing through the projected arguments gives precisely the η tree of q. This proves the split. No equation at an omitted address is needed.


## A finite decision at given terms

For a fixed pair try the first two passes. Reject a wrong exterior head or a wrong type operand. Start with the root and all public addresses visited in those passes. Take prefix closure. For any newly required address, first traverse its parent if necessary, then test that exterior pass, adding every address of every public visit on the pass. Retain the same delayed assignments down each branch. Stop on a mismatch, or when no new pass is needed. There are only as many passes below f as spines in S. Each is a head calculation on a well-typed finite term with fresh inputs.

The test succeeds precisely when some R satisfies conditions 1–3 for this pair. The result is then the **least** such R. Indeed any permissible R must contain the initial set, and closing under visits and taking parents preserves containment. Each newly tested calculation is independent of tests at other branches. On failure no larger such R can avoid the mismatch. On success the three conditions hold by construction. Failure need not exclude other deletions with other choices of maps.

### A minimal split has to use everything

Now **assume** the full open split. With the traversal of [pass composition](global-layer-origins.md#exact-replacement-of-visits), call the first two public words P and F and the word at each address a in the remaining η tree σ(a). The root belongs to P, since an independent p could not otherwise be exposed. Every public visit in a child pass has all its public parent visits in that pass or a preceding pass on that branch. This is the creation rule for references. Thus starting with P and F and iterating σ gives, on taking the union of supports, exactly the least R. Explicitly each iteration gives addresses required by closure under visits. Prefix closure adds nothing to the growing union, by induction on these iterations and the preceding-pass observation.

By the exact replacement rule these are just the addresses **actually visited** on some finite initial part of the iterated branch before the final S variable. Each needed address occurs by a clock at most 2m−1 with m the number of spines of S. Indeed the cumulative supports start nonempty and add an address in each round until stable. No estimate on the length of the words or the size of the operands is used.

Consequently if any split exists with b:O, choose one on a closed S with the smallest number of arrows. Every public address must be visited before that bound. Otherwise S|R has strictly fewer arrows and the proof above gives a smaller split in the same context. In particular an [extremal group](global-pass-depth.md#exact-last-occurrence-depth) cannot be on a spine needed solely to give itself back at the final variable. All the types and terms of the reduced split are ordinary System F.


## Removing vacuous type slots

After pruning, consider any actual split at S. All vacuous universals of S may be removed simultaneously. The inputs supplied at a given vacuous slot need not be fixed across the calculation. In particular new vacuities after pruning present no problem.

Use the same maps, now for removal of ∀B.U with B absent from U. In r instantiate at O and in i abstract an ignored B. Use the structural maps through the rest of the type. Then i r at a public lookup changes the corresponding actual type arguments to O. It leaves every term argument in place up to the recursive wrappers, since the variable is vacuous. It also preserves the pending stack after each written prefix.

To see why every required type operand stays correct, use the **old** traversal. Erasing changes of type annotations, type values and the extra wrappers, head steps are identical. A term application cannot branch on a type argument. At a retained exterior universal, the result must have exactly its incoming fresh variable. Track the [bare transfers](global-composition.md#every-terminal-uses-the-whole-path) giving this argument at the old surviving neutral. These can be read on ordinary delayed substitutions. Private steps and copies of references preserve the variable. Every public transfer on its path is at a nonvacuous slot by a surface visit at any one terminal occurrence of this variable. So none of these arguments was overwritten. This includes the exterior answer of Z. Deleted exterior instantiations are ignored on insertion. No assumption is made about equality at the other type arguments. There is no need to regenerate cases for the changed types. Thus the same exterior induction gives the smaller split.

A change to ∀B.U with B still occurring in U would require a different proof. Even for ∀B.B, projection to I=∀C.C→C by application at I has no right inverse with b:O. At that tag choose the bottom-only predicate in the unrestricted graph model. With b at bottom, any value passing ∀B.B returns bottom there. The identity passes I and is nonbottom.

## A stack for successive pairs of heads

In the ordinary traversal for the [fixed iterates](global-successive.md#the-same-execution-must-return) count all public visits at clocks 2k and 2k+1, in order, before the final variable. For each visit write the **execution of the particular slot** at which its terminal variable was assigned. This can be the visit itself. Put a plus when the distance from that binder to the terminal is even, including distance zero, and a minus if odd.

**The word is a balanced parenthesis word with these execution labels.** Each plus pushes its label, each minus pops the current top with exactly that label. Start and end empty. In particular the sum for each label separately has nonnegative prefixes and zero total. Counts are for the two clocks together. A label can occur in many pairs and can be pushed many times.

### Proof including the private work

Use the original symbolic traversal, with no moved cases. For the current exterior answer L take the transfer tree rooted at its introduction. The surfaces of the two passes walk out to the variable giving the operand at the first neutral head and back from that very variable to the root. This follows from the [surface comparison](global-composition.md#every-terminal-uses-the-whole-path) at distances zero and one. In either direction a step from the supplying endpoint of an assignment to the receiving endpoint is at even distance, the reverse at odd distance. A walk from and back to the root of a tree gives exactly the stack rule, with each tree edge as its label.

For each new compound choice root a separate tree at the supplying side's literal for that [particular execution](global-mixed.md#tracking-one-execution). Add the edge to the variable receiving it. As for a fresh answer, a public transfer of a bare variable adds an edge from its existing vertex to the receiving variable. Retain the vertices of copied entries. A further literal type application made as a new choice has its own execution. No two edges are identified by equality of their ordinary types.

A private scrutinee begins at its literal result on the supplying side. Its prefix crosses the corresponding assignment. Stop the walk on the constructor with its literal goal. By the marking argument this goal has the same execution and is at the same root. In between, skipping nested scrutinees, each public visit crosses the edge of its terminal for the same reason as on an exterior surface. Declarations at inherited terminals retain the endpoints of the original transfer in that copy. A bare goal joins only the same lexical variable and thus the same vertex. The operand parameters retained in a tuple are identified with the caller's parameters at the very same choice. Copying the other entries retains their own declarations. These are precisely the matches required in the transfer-tree argument. A case with a saved private suffix resumes at the old caller goal, so a nested scrutinee is inserted as a complete closed walk. The first and last visits of a scrutinee are included, even for a constructor at a variable domain without introductions. There is no exterior neutral under an unresolved case. Thus all omitted subwords are balanced by induction, proving the assertion for the entire pair.


### Consequences for minimality

Minimize first the number of arrows then the number of universals of a closed carrier in the split problem with b:O. It has no vacuous binder. Every terminal is visited on the iterates before the final variable, and thus every binder must have both an even and an odd occurrence, **including distance zero** as even. In fact at least one even terminal of each binder must be reachable down the domain tree without first passing an odd terminal of that same binder. For the first visit using one execution of this binder must be even, and all parent visits precede it with that very binding. A binder with its only even terminal on its own spine gives exactly one odd visit in its creation pair and never a terminal visit at a later pair.

### Matched intervals under expansion

There is more structure in [replacing visits by passes](global-layer-origins.md#exact-replacement-of-visits) than ordered retention. In a word of consecutive clocks 2k,2k+1 take any matching plus and minus at an execution of X. In the corresponding two expanded blocks at 2k+2,2k+3, there is **one matching pair per edge** of the transfer path Pₓ in the mediating calculation. These pairs are nested and preserve the binding to that execution. They enclose all the expansions of the old intervening visits. Disjoint old pairs can be sent to disjoint pairs.

Indeed each individual block walks between the two endpoints in the transfer tree, with balanced case words inserted, in the calculation on the fresh S variable. In a plus block the walk from the root leaves exactly the edges of Pₓ as unmatched pushes, in order. In a minus block it starts at the other end and leaves exactly the corresponding unmatched pops in reverse order. This can be checked by cancelling locally matched pairs in the block alone. The labels of the two paths are the same executions, as the delayed arguments in the new calculation use the earlier choices of **that activation** at both visits. Instantiating at the old actual operands leaves this block and its old terminal distances intact. Inducting on the interior matched pairs now gives the assertion. At a clock boundary crossed by a matched pair the new boundary is still enclosed.

In particular the two visits used to carry an old pair cannot be chosen in unrelated closed excursions. This condition can be stronger than sign, operand and order even for a single repeated label. In a word a+ c+ c− a− the outside pair and its interior cannot be carried to a+ a− c+ c− a+ a− by this rule, even though the first and last visits have the required signs and label.


## Checks and limits

In the [two-guard calculation](global-layer-origins.md#all-visits-for-the-two-lists), keep only the state marks Q. The resulting pairs remain balanced. Write Pⱼ for an adjacent Qⱼ+ Qⱼ− pair. The words at clocks 4 and 6 are

    Q₁+ P₂ P₂ Q₁− P₂
    Q₁+ P₂ P₃ P₃ P₂ Q₁− P₃.

The only possible marked images of the state choices have subscripts increased by one, since the state operand W must be retained with the shifted constructor origin. In particular the match at Q₁ in the first word would need a match at Q₂ in the second enclosing two P₃ pairs. Neither P₂ does that. This already violates the interval requirement, even on ignoring the guard operands which [failed a different test](global-layer-origins.md#all-visits-for-the-two-lists). The subsequence still exists. In the test of the word it matters to run enough layers to reach both clocks. Initially a trial expecting the first failure at 6 to 8 found it already at 4 to 6. The corrected check uses five layers.

Here is a short deletion test. The proof with two separate projections also applies at U ≤ V, with any two masks satisfying the corresponding exterior tests and public containment. Use I=∀A.A→A and V=∀A.(A→A)→A→A. Put

    e p [A] g y = g (p[A] y)
    d h [A] z   = h[A] id z.

The first external pass needs the public root, the g address and the input of g. Dropping just z from the exterior allows dropping y, but if the public projection also drops the input of g it loses even the required first head. On the other hand a pair obtained by dropping an exterior input and reinstating a constant in its place fails on the whole type and succeeds when that input is omitted from the test. These are examples of why the two masks matter.

The stack crossing test can also be illustrated by the type

    ∀X.(∀Y.(∀Z.((Z→Y)→X)→Z)→Y)→X.

To reach the X terminal below Z with these executions requires pushes at X,Y,Z. The negative Y and Z terminals are available only strictly below that negative X terminal. Even with fresh invocations of the inner spines there is no way to pop the original Z before reaching a negative X. Every binder has both signs and an initial even use. The stack rules out this shape for a minimal carrier.

On local feabc18 plus these changes, `python3 -B experiments/global-projection/pruning.py` with Python 3.13.13 (script SHA-256 `f20fa7c98121203de23818e35fe533c3211bd24cdc70073cb533d7bff54bfc65`) checked the following.

* The open projection then insertion calculation in the order r(i p) passed 882 tests on closed types through seven nodes with all prefix masks, with and without removing vacuous binders. Another 11 typed checks included the callback controls, a reinstated constant, and the Joint and Binary recovery and iteration controls. There were 8,021 cached contractions with limit 20,000.
* On the weak coalgebra through 1,2,4,8,12 layers and the two-guard example at five, the 200 public visits in total gave balanced labelled words per head pair. The largest traversal used 3,507 steps with limit 50,000. The interval comparison on state pairs first failed from clock 4 to 6 despite ordered inclusion.
* Of 10,180 types through ten nodes, 9,149 have a vacuous slot, 988 further types have a binder of only one sign, and nine further types have an even use blocked by a preceding odd use. This leaves 34 shapes before the other conditions. Joint fails the second test and Binary survives all three. These are conditions on **minimality**. They say nothing adverse about the actual reader equations.

The finite tests do not implement the full least-set search. Independent reviews checked both projections, the dynamic assignment and case argument, nested intervals and the two-guard comparison. The stack crossing example and the antichain observation for an assignment with only its initial even use were suggested in review. The general results are ordinary proofs conditional on the earlier marked traversal and exact substitution. The original question remains **open**. Can a detached part which must be actively visited nevertheless be removed by specializing the enclosing application, without requiring its private type operands to be small?
