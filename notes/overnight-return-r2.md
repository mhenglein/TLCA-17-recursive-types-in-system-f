# Can the same returned value be needed at every depth?

15 December 2026 · 17-RETURN-R2 · [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721729269) · draft ordinary argument based on c0528d5.

**Open identity step.** [From raw open conversion to the contributing occurrence](#from-raw-open-conversion-to-the-contributing-occurrence) proves the head, exact mixed arity and selected leaf at every surviving argument. A scoped Lean test covers both η rules. Labelled gate replay and the full obstruction remain separate.

**Current candidate.** [A syntactic argument against the full premise](#a-syntactic-argument-against-the-full-premise) proposes an obstruction for every finite carrier, using the group order of [17-ARBITRARY](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md) and a direct retyping of a single surviving argument. The [stress test of (67) and (68)](#stress-test-of-the-cut-and-height-steps) gives the exact scope of arbitrary cuts, a second proof of the later word and a one-pass restriction argument. It also handles [free carrier parameters](#finite-carriers-with-free-parameters) without changing the word. This is an ordinary draft for review. Earlier open and conditional conclusions below record the route to it.

**Answer to the smaller-carrier test.** [Two meanings of projection](#two-meanings-of-projection) separates the questions. At W(U), an output-preserving idempotent through the strictly smaller U always follows from the full G law. Requiring a section on **every** open value of the smaller type changes the result. A [fixed 269-node carrier](#a-fixed-carrier-with-unbounded-minimum-size-for-proper-splits) has closed examples with both returns on a restricted input, with unbounded minimum sizes for such proper splits. These examples fail the full law. The unrestricted result for full solutions is conditional.

**Conditional draft.** [The projection test](#conditional-counterexample-to-an-arbitrary-smaller-projection) reduces the proposed implication to nonexistence in (5). Given any such solution, a new full G example with both common returns would force every output-preserving split to be an isomorphism or use at least eight **more** type nodes. The bound is sharp. The obstruction for the constructor (45) is unconditional. The full rule and the two common returns still need the assumed solution. A [smaller one-map solution](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/4a1712374aed4ba9a1fa5dee0e61864929d1f24d/notes/overnight-return-r2.md#L1030-L1073) follows at W(U) without any requirement to preserve outputs.

**Earlier result.** [Two earlier returns at the whole carrier](#two-earlier-returns-at-the-whole-carrier) gives an equivalence for the full open G law. From any solution one can obtain another where the same inner position takes the leading and local callbacks, both transfers survive the local ordered test, and a matched return at the whole carrier carries every later fresh type. The replacement test (20) requires identity on a free value. Existence is open.

**Update on repeated activations.** [Direct repetition](#a-restriction-on-recurrent-transfers) is impossible when an input mentions both the leading and local type and the sole transfer of the local type is back to its own binder. [With a return](#joint-use-with-a-leading-binder), any closed one-map solution would give closed full G programs on a new carrier where the same binder serves both roles, even carrying the two open callbacks and their shared input. The construction is conditional. Even a detached [deepest variable](#detached-descendants-and-actual-private-returns) needs an earlier return through an actual private universal. [One whole-carrier choice](#one-whole-carrier-choice-can-serve-arbitrarily-many-returns) can do this arbitrarily often on smaller payloads. The earlier [power argument](#continuation--can-a-binder-serve-itself-and-its-ancestor) and the smaller-payload examples do not give the assumed solution.

## Test and scope

Use [Mendler's rule](../sources/mendler.md#what-is-computed) with the one fixed positive body

    G(A) = ∀Y.(∀X.(X→A)→Y)→Y
    step(Y) = ∀X.(X→T)→(X→Y)→G(X)→Y.

The path to A crosses two arrow domains. Require R[Y] g (C p) = g[T] id (R[Y] g) p at independent Y,g,p. Use finite explicit System F and raw open βη as in [the working interpretation](../research/problem.md). T,C,R in a proposed solution must be closed. Write O=∀Z.Z and I=∀Z.Z→Z. When passed at I, id denotes the polymorphic identity. This test concerns the general positive fragment.

The [earlier example](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/874a122e882ab279c1bd86dd50907ee1b513ab60/notes/overnight-retraction-cycle.md#why-size-need-not-decrease) has a possible assignment containing all of T, but the actual assignment fails. Test **actual** return dependencies instead. In the [mixed unfolding](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d7e656ac85f59ccb36718c90e29715045f2c2b2d/notes/global-unfolding.md#mixed-replay), one might hope a finite tuple of earlier tests, or a strictly weaker type, can always replace the return branch once enough steps have been taken. Ignore unused fields and test this on the recovered first map itself. Keep the unspecialized p and an arbitrary number of later recursive calls. Challenge the argument with the [constant-child control](global-recovery.md#keep-the-same-body). Finally test the fresh argument, including the source of its type variables.

**Outcome.** The following typed example needs a split of T through each of two consecutive return levels, at every traversal, to preserve its actual first map in this replay. It meets the payload, recursive call, finite tree and constant-child tests simultaneously. Its first map fails on a free child. It refutes a decrease based on these tests and the necessity of the return alone. It does not refute a decrease using the full open identity or show that every implementation needs that branch.

For the part using the **actual open equation**, start at [strict descent](#strict-descent-from-the-original-one-map-equation) and [the simultaneous restriction](#a-simultaneous-restriction-at-every-binder). A smallest one-map carrier must be connected at its leading slots. In a calculation distinguishing both sides at every binder, every transmission at a compound type cancels in a matched pair or disappears. The surviving operations at atoms iterate by substitution. Their finite support can stop shrinking. [The controls](#two-controls-against-stronger-inferences) show the distinction between structural necessity and the full equation. **The global question remains open.**

## A finite example

For arbitrary closed B with chosen closed b₀:B put

    V(D,A) = ∀U.U→(U→D)→A
    Q(A) = ∀D.V(D,A)→(A→D)→A
    H(A) = ∀X.(X→A)→(X→Q(A))→G(X)→B→A
    T    = ∀A.(B→A)→H(A)→A
    pack[X] j = ΛY.λs.s[X] j
    G(f) q = ΛY.λs.q[Y] (ΛZ.λj.s[Z] (f ∘ j)).

In pack the codomain of j is implicit. The action G respects identity and composition by both η laws. No equation on arbitrary encoded pairs or trees is assumed. Define these terms in order.

    E b[A] e h = e b
    π t = t[B] id (ΛX.λr n q b.b)
    tag q = q[B] (ΛZ.λj:Z→T.λd.λo.π (j (o[Z])) d o)

For this last formula and the example take B = D₀→O→P₀ with O=∀Z.Z and arbitrary finite closed D₀,P₀. Take b₀ = λd o.o[P₀]. This includes the type from the constant-child control. For other inhabited B one may instead take tag constantly b₀, dropping the constant-child conclusion. All equations below except the one about propagating π through the constant child hold for any closed tag:G(T)→B.

Use the [reader transport](open-residual.md#a-different-carrier-keeps-the-recursive-call) with the new fields. For f:D→A, d:A→D, v:Q(D), h:H(A), define

    lift(f)[U] z k = f (k z)
    after(d,l)[U] z k = d (l[U] z k)
    base(l) z = l[D] z id                       for l:V(D,A)
    M(f,d,v)[L] l m = f (v[L] (after(d,l)) (m ∘ f))
    pull(h,f,d)[X] r n q b = d (h[X] (f ∘ r) (λx.M(f,d,n x)) q b)
    C p[A] e h = h[T] (λx.x[A] e h)
                   (λx.ΛD.λl d.l[D] (x[D] (d ∘ e) (pull(h,base(l),d))) id)
                   p (tag p).

Thus C:G(T)→T. It does not refer to the recursor. Now define

    K_s[X] r n q b = C (G(s ∘ r) q)                s:T→T
    J x = x[T] E K_id.

For free Y,g use a Church pair W=∀D.(Y→T→D)→D with projections left and right. Only simplify a projection when its input is a constructed pair. Let

    y = g[O] (λo.o[T]) (λo.o[Y]) (pack[O] id)
    F t = pair y t
    e b = F (E b)
    a[X] r n q b =
      pair (g[X] (λx.right (n x[T] (lift(F)) right)) (left ∘ r) q)
           (C (G(right ∘ r) q))
    R[Y] g t = left (t[W] e a).

The pack in y has type G(O), so no free inhabitant of Y is needed. Here e:B→W and a:H(W). The two parts of a are defined without using a itself.

**Exact computation.** Write Rg = R[Y] g. With fresh p:G(T),

    Rg (C p) = g[T] J Rg p.                                      (1)

Indeed the first map on x reduces to

    right (F (x[T] (right ∘ e) (pull(a,F,right)))).

We have right ∘ F = id, right ∘ e = E and pull(a,F,right) = K_id. In the last equality only the second projection of a is used, so n is ignored and the original r is recovered. The recursive map is λx.left (x[W] e a). Here lift(F)[T] z id = F z and base(lift(F)) = F. The η contraction restores the very same Rg. In particular no iteration count or fixed child is substituted for that recursive function.

### Simultaneous controls

* J (E b) = E b, and J (C q) = C (G(J) q) for **free** b,q. This follows from K_id. In particular if j:X→T satisfies J ∘ j = j, then J fixes C (pack[X] j). Starting with E ∘ l for any open l:X→B, close under this rule in arbitrary fresh contexts, including abstracting the next child variable. Induction gives all finite trees so generated, with no bound on their depths or the types at their branches. This says nothing about every closed term of T.
* On **all** G inputs the decoder R[G(T)] (ΛX.λi r q.G(i) q) sends C q to G(J) q. At pack[X] j it returns pack[X] (J ∘ j). Thus the one-map test passes on the family just described. It fails at an arbitrary j. The step and the decoder need no test for membership in that family.
* Let w t = C (pack[T] (λ_:T.t)). Then π (C q) = tag q, π (E b)=b and π (w t)=π t for fresh t by two η contractions. Hence π (wⁿ (E b))=b for all n. With constant tag this last preservation already fails at n=1 for an independent b. The example does not assume a pre-existing solution as the [lifting argument](global-recovery.md) does. It proves only (1).
* The fixed payload on the right of (1) is the original free p. One can supply arbitrarily many fresh p's in succession to the returned call, each time with the same g. No inside use of the first map as identity is required to do this.

## How much of the return is used?

Keep Y,g fixed. Let P be an intermediate answer type, b':B→P and a':H(P) its handlers. Fix N≥2 and maps u:W→P and vᵢ:P→W for 0≤i≤N. Require only the following equations for i>0 on arbitrary open inputs.

    vᵢ (b' b) = e b
    vᵢ (a'[X] r n q b) =
      a[X] (vᵢ₋₁ ∘ r) (λx.M(vᵢ₋₁,u,n x)) q b.

In particular **do not assume** vᵢ ∘ u = id. Write

    rᵢ = right ∘ vᵢ ∘ u ∘ F : T→T
    Rᵢ t = left (vᵢ (t[P] b' a')).

For every 2≤i≤N compute

    Rᵢ (C p) = g[T] (λx.rᵢ₋₁ (x[T] E K_{rᵢ₋₂})) Rᵢ₋₁ p.          (2)

The node at i gives the recursive argument Rᵢ₋₁. For the first map the second field of C uses D=T, l=after(u,lift(F)), d=right ∘ vᵢ₋₁. In particular base(l)=u ∘ F. This gives the outer rᵢ₋₁. At the base slot d ∘ b' = E. In the handler slot d applied to a' uses the node equation one level lower. Its second projection ignores n and applies C after G on

    right ∘ vᵢ₋₂ ∘ u ∘ F ∘ r = rᵢ₋₂ ∘ r.

There is no projection of a reconstructed arbitrary pair. This is the second use of the return. The formula exposes the contribution of each level even when successive maps differ.

### Why both levels are needed

All comparisons use [typed endpoint normal forms](diagonal-argument.md#normal-forms), valid for raw conversion. Suppose a:T→T and K:H(T) are independent of x:T and

    a (x[T] E K) = x[T] E K_id.                                  (3)

Normalize a z first at fresh z:T. Replacing z by the neutral x[T] E K cannot create a β redex, since its head is free. It cannot create an η redex at an old binder either, after renaming binders fresh. Normalize the replacing term first. The right side has short form with exactly the head x, three eliminations and no occurrences of x in the arguments. The only possible source of that head is z, and substitution already supplies three eliminations. The short form of a z must therefore be z. So a=id and K=K_id. This uses an open neutral, without assuming that J is onto.

Apply this to (2) when the first map is J. Then rᵢ₋₁=id and K_{rᵢ₋₂}=K_id. For the latter, C is injective for conversion. Apply both sides to fresh A,e',h' and compare the explicit q argument at h'[T]. Test K at X=T,r=id,q=pack[T] id and arbitrary other arguments (or fresh variables). Cancellation of C and then of pack gives rᵢ₋₂=id. Conversely both identities suffice. Thus

    first map at i equals J  iff  rᵢ₋₁ = id and rᵢ₋₂ = id.        (4)

For each required index l, if vₗ ∘ u factors through any type S, then T retracts into S by precomposing that factorization with F and postcomposing with right. The retraction permits the parameters of the factorization, including Y,g. Extra inert fields do not change this implication. It requires no hypothesis on whether S contains a copy of T. It does not require storage of arbitrary Y information either.

For any number m>0 of consecutive traversals take N=m+1 and read (2) at N down to 2. Preserving J throughout is equivalent to preserving the designated T projection at **every** index 0 through m. At each step the next function in (2) is the actual Rᵢ₋₁, not an asserted equality of that function with Rg on arbitrary inputs. The unbounded computation (1) is realized separately by P=W, b'=e, a'=a and all maps identity.

### A second private choice inside the callback

In this same calculation, the input of type V(D,A) is invoked at U=D. The instance of D in the first map is T. Thus the encoder sends the neutral x[T] E K through the inner choice U=T **before** the outer return. Resetting just the U input in lift(F) to o[U] loses the map. More quantitatively, after the instantiation D=T vary the callback in a to

    ΛU.λz k.F (a₀ (k z))                         a₀:T→T.

Use the same modified a in the step equations and throughout the replay. The first map in (2) becomes

    λx.(rᵢ₋₁ ∘ a₀) (x[T] E K_{rᵢ₋₂ ∘ a₀}).

Indeed base(l) now ends in u ∘ F ∘ a₀, and the node's second projection still ignores n. Hence preservation requires **both composites** to be identity. With full outer returns this forces a₀=id. With arbitrary returns one cannot demand the factors separately be identities. Any factorization of a₀ must itself accommodate a retract of T. This is an actual intermediate type choice and does not assume access to x before the callback. There is no lower bound on an implementation allowed to remove the extra U binder and change the programs together.

### Finite replay with a different return at every level

For clarity here is an implementation of the hypotheses of (2) for any return type S, insertion l:W→S and separate projections mᵢ:S→W. This adapts the mixed replay of [d7e656a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d7e656ac85f59ccb36718c90e29715045f2c2b2d/notes/global-unfolding.md#mixed-replay). The symbols b' and a' on the encoder side do not use W or any mᵢ.

    P₀ = S
    Pₙ₊₁ = ∀L.(S→L)→(B→L)→(∀X.(X→Pₙ)→(X→Q(Pₙ))→G(X)→B→L)→L.

Write leafₙ, baseₙ, nodeₙ for the three injections at level n, with leaf₀=id and the last two only at positive levels. All are plain Church introductions applying the corresponding argument. Use Δ(f,d) on the four node fields at X to mean

    (f ∘ r, λx.M(f,d,n x), q, b).

It composes by composing the forward maps in order and the backward ones in reverse order, by βη on the displayed definitions. Use an auxiliary o:O in the replay only.

* upₙ:Pₙ→Pₙ₊₁ preserves leaves and sends other branches to o at the output type. At zero use leaf₁.
* down₀:P₁→P₀ preserves leaves and sends other branches to o at S. downₙ₊₁:Pₙ₊₂→Pₙ₊₁ preserves leaves and bases. At a node it rebuilds the node with Δ(downₙ,upₙ) on the fields.
* At P=P_N use b'=down_N ∘ base_{N+1}, and a' the whole node injection at N+1 followed by down_N. Use u=leaf_N ∘ l.
* Let V₀=m₀. Let Vᵢ₊₁:Pᵢ₊₁→W read a leaf by mᵢ₊₁, a base by e and a node by a after Δ(Vᵢ,leafᵢ ∘ l). Set vᵢ = Vᵢ ∘ downᵢ ∘ … ∘ down_{N−1} with empty string at N.

Leaves survive each down, so vᵢ ∘ u = mᵢ ∘ l. In the node case for i>0 the backward string is up_{N−1} ∘ … ∘ up_{i−1} ∘ leaf_{i−1} ∘ l = u. The forward string is vᵢ₋₁. This gives the equations above, including at i=1. No η rule for a free sum is used. S=T already suffices by l=right and mᵢ=F, whereas mapping even one leaf constantly to F(E b₀) fails (4) for a traversal testing that level. These alternatives differ on a free variable by normal forms.

## A new test on where the answer comes from

On a free x:T, J x cannot equal x. At fresh L,e',h' the former starts x[T] and the latter x[L]. Even with arbitrary r,s independent of x, r (x[T] E K_s) cannot equal x. Normalizing r z and substituting this neutral for z cannot delete any of its initial eliminations. The short answer x has none. This disproves the full law for the displayed C,R on a free p,g,Y and every proposed repair of that particular form. It does not exclude a different C,R at the same carrier.

Here is a restriction independent of this example. It uses the full identity missing from (1).

**Cut test.** Work in an ordinary open β computation with result the fresh type atom L. Suppose it must expose a neutral j v · Σ, where j:X→T, T closed and Σ fills the whole leading telescope of T by independent fresh arguments. Its final result slot is instantiated at L. At any intermediate expression cut out a subterm t:W, where L is absent from W. Require that every enclosing binder used freely by t has type independent of L (or has been substituted away). Type binders are renamed away from L. In particular this applies to any exposed closed-over argument under no binders. Mark each free occurrence of L in t alone. The final operand at that result slot **cannot** descend from any such mark by substitution. This holds at all copies of t.

Indeed change L in t alone to a fresh L′ and each external free variable of L-dependent type in t to its copy with L′. The result type of t is unchanged. This is a typed replacement. The external j is unchanged since its type omits L. Merge back the free names. The same β steps run before merging, with exactly the same applications, duplications, erasures and head. Type substitution cannot turn a compound into a bare atom or capture a free name. Thus a marked origin would give that operand L′. But the common head already has the exact eliminations to the result of T. Its final result would be L′, impossible at L. Comparison on a demanded atomic result uses long forms, so η shortening at intermediate function types cannot evade the test. For open conversion one first chooses the typed β computation of the applied comparison, rather than assuming that an arbitrary raw derivation is a typed trace.

For the one-map equation use independent X,j,Y,s. Apply the recovered map to v:X and Σ as above. For the first map of the full law one can instead use x:T in place of j v. The test applies to any private return component whose type was fixed before L, even W=T. It also applies simultaneously to several disjoint components by renaming each separately. An ignored component contributes no origin. A later type application mentioning an arbitrarily large operand does not create an exception for a compound.

**Limits.** This only excludes transmission of the already supplied final answer type through such a cut. A returned function can receive L afterwards. The elementary example W=T, t=x, context t · Σ recovers x · Σ exactly, with L supplied by the context. Also the binder hypothesis matters. At W=I=∀A.A→A the term λf:L→I.f ℓ can use ℓ:L inside a term at I. Renaming just ℓ there is ill typed. One must expose the actual substitution or account for the type L→I. These are the two points where counting syntactic casts or earlier appearances of L gives no well-founded decrease.

## An exact consequence for private cuts at arbitrary T

Here is a stronger version of the fresh cut test. It applies even when the return is a function. Read T as a leading telescope Σ of type binders and term arguments, ending in L, a type variable bound in Σ. Write x · Σ for elimination at independent fresh variables in that order. Form a graph with one vertex for each slot. Join a term slot to every type slot whose variable occurs free in its domain. Keep the connected component of L and call its sublist Δ. Let Γ be the complementary list, keeping order within each. Write U for the type given by Δ ending in L. A vacuous type binder or a closed domain outside this component is permitted. There are no scoping links between Γ and Δ. This is the leading group calculation of [the dependence draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d7e656ac85f59ccb36718c90e29715045f2c2b2d/notes/global-dependence.md#a-finite-graph-of-choices). The argument here is purely syntactic.

Suppose a typed intermediate expression at L has form

    C[t] = x · Σ             x:T, t:W,

with x and Σ fresh relative to the older context. Here C denotes an expression with one marked hole, unrelated to the constructor notation above. Allow arbitrary older parameters. W has no free type variable introduced by Σ. Take an **exposed** cut, meaning t is typed in the outer context, without depending on any binders of C over the hole. This includes a function at the head with its pending eliminations. All eliminations and all terms can use arbitrary impredicative instantiations. Say the cut carries x if the surviving head comes from t. Equivalently, replace x just outside t by a separate fresh copy and check for head x. This test is insensitive to copies made by subsequent β reduction.

**Cut criterion.** If the cut carries x, then U retracts into W, allowing the older parameters and o:O. Conversely, given such retractions for any finite list W₁,…,Wₙ, the exact open comparison x · Σ can be relayed through all those types in sequence. This converse concerns the comparison, with no claim that an encoder has access to the relay terms.

**Separation proof.** First use a distinct copy x₀ outside t. The entire normal form is still x · Σ by merging free names. Now replace **every** slot of Σ in t alone by fresh copies Σ′ with the corresponding types, leaving x the same. Unlike changing just L this step also separates detached slots. It preserves typing at W. Merge back the copies. Identification of fresh free term and type names cannot create a β redex or make a bound name disappear from an η freshness test. Thus the short form before identification already has head x, and every slot is exactly its original or its copied variable. No applications or abstractions at such arguments could have disappeared by identification.

L must be original by the result type. On each edge both endpoints use the same side because the type of the supplied variable must be the domain with the just supplied type slots substituted. A free type occurrence distinguishes the two choices even in a nested arrow or universal. Consequently all of Δ is original. The whole copy Δ′ in t can be specialized away without changing the answer. This simultaneously discards its types and the values at their dependent domains, including any duplicated uses in the marked term.

Specialize the type slots of Γ, Γ′, Δ′ to I, the corresponding term slots to eliminations of o, and x₀ likewise. Replace x by the abstraction over Σ returning z · Δ with z:U fresh. The resulting t is a function of z and the older parameters only. The rest of the expression, abstracted over Δ with a free hole variable w:W, is the decoder. The composite on z gives z · Δ under these abstractions, hence z by both η laws. This also proves the conclusion when some slots are vacuous. For the one-map test j v · Σ one may set j=λ_:X.x and retain the same surviving head origin. One does not identify free type variables with existing bound ones.

Conversely form u:U by abstracting Δ in x · Σ, holding Γ fixed. Apply the given encoders successively with each decoder just after its encoder, nesting the next crossing around the previous decoded value. Finish by applying to Δ. Each cut before a decoding can be made independent of the outside Δ by freshening the inner abstractions. Each carries the same x. This works for n=0 as well. In particular the identity comparison alone allows an arbitrary number of crossings at W=T. The term in the cut can retain the whole pending computation and obtain the final fresh type **later**.

A simultaneous form of the necessary test is useful. In one actual typed β computation, apply the argument at each exposed cut carrying the surviving x, independently of the substitutions or permutations since the previous cut. Every such W admits the **same** lower bound U. At any disjoint family of these positions one may give separate copies of Σ to all positions together. Again the final Δ must be outside all of them. There is no assertion that the cuts exhaust the proof, or that a cut involving some fresh type variables has this bound. At a cut under an undischarged binder one must account for that binder in the type first.

## Strict descent from the original one-map equation

The bound U is not an arbitrary truncation. For a smallest one-map carrier one has U=T. Here is a proof also establishing that the necessary condition applies to an actual single call. Use the [one-map equation](global-one-map.md#necessity)

    c : ∀X.(X→T)→T              d : T→G(T)
    d (c[X] j)[Y] s = s[X] j                         (5)

for independent X,Y,j,s. Assume closed T,c,d in this section. A full open solution at G gives (5) with its own T. The argument also works throughout with the one extra parameter o:O.

**A single actual use.** There is a list Ω for T ending at Y, with only Y,s free apart from any allowed o, for which

    (c[X] j) · Ω = s[X] j.

Start d t[Y] s with t:T formal. Weak-head reduce, replacing a demanded t by the long encoder with a new independent Xᵢ,jᵢ:Xᵢ→T each time. Keep the entire stack. After merging all these pairs and expanding remaining t, this follows the original head computation. A demand opens the leading introduction of the long encoder, with a nonempty stack since Y is fresh atomic and T closed. Thus there are finitely many demands by typed normalization. The final head is s. Its operand must be one particular Xᵢ, since a compound cannot merge to X and Y stays free. In particular there was a demand. Finish expanding any remaining t with a distinct pair. The short map answer must now be jᵢ. Indeed identifying the free names preserves short forms, and no other j has the required domain.

Return to just before demand i, when the whole expression was t with a list of eliminations. Keep the encoder at this head with Xᵢ,jᵢ. Use a common different X′,j′ at all earlier demands and expand every remaining t in the list at X′,j′ too. Continuing reproduces the separated computation with just these identifications, including later uses with arguments depending on Xᵢ. The list itself came before that pair. Close X′ by O and j′ by λw:O.w[T]. Renaming the chosen pair gives the assertion. This uses neither falsity of some field type nor an assumption of one use. Compare [the earlier restricted isolation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/874a122e882ab279c1bd86dd50907ee1b513ab60/notes/overnight-retraction-cycle.md#a-single-call-at-a-fresh-index).

**Freeze the detached arguments.** Split the leading part of Ω according to Γ and Δ. Leave the tail, if present, unchanged. Rename Y,s to Y′,s′ in the Γ entries only. The domains agree by the graph partition. The result type feeding the tail uses the terminal Δ choice. By merging, the short result is either s[X] j or s′[X] j. It has type Y, so only the first is possible. Set Y′=I and s′ constantly the polymorphic identity. This gives a fixed closed Γ₀ with the same equation. No inhabitant of an arbitrary detached slot was assumed.

Let P:T→U supply Γ₀ and abstract Δ. Let I₀:U→T ignore Γ and supply Δ. Then P I₀=id_U by η, writing juxtaposition of these maps for composition. Read c[X] j at U by P, and read the remaining Δ entries and tail as a decoder d₀:U→G(T), abstracting Y,s. Thus d₀ (P (c[X] j))[Y] s = s[X] j. In particular

    c₀[X] k = P (c[X] (I₀ ∘ k))           d₁ u = G(P) (d₀ u)

solve (5) at U. This uses the actual fixed instances and **both** maps, with P I₀ in this order. If Γ is nonempty the type has strictly fewer nodes. Hence a minimum-size closed one-map carrier has just its terminal component. At a minimum carrier every exposed private return as in the cut criterion carrying x must admit the whole T as a retract, with the auxiliary permitted there. These arguments do not promote (5) at a smaller carrier to a full recursor on that very same carrier.

## Which return positions must really be active?

For a second descent allow the single auxiliary o:O in both programs in (5). Still require T closed, independent X,Y,j,s, raw open conversion and **no** equations for o. Call this the relaxed test. Nonexistence for the relaxed test would imply nonexistence for the original one. A smaller solution of the relaxed test alone need not supply closed programs.

**Claim.** In a minimum-size relaxed solution, every occurrence of a leading variable in the leading term domains must participate in the calculation below, for **every** isolated list Ω giving (5). This includes leaves under nested type binders. Relative to those domains each nonterminal leading variable has both signs. The terminal one has a positive occurrence there. Empty and detached components have already been excluded. The test distinguishes occurrences, even when the same type is supplied at many slots.

Write Aⱼ for the leading binders, Aᵣ the result atom, Wⱼ for the actual type operands in Ω, hᵢ:Dᵢ(W) for the leading term operands, and τ for the remaining eliminations from Wᵣ to Y. Keep their original order. The only possible free type in Wⱼ is Y. Introduce independent fresh atoms Qⱼ. Give each occurrence e of Aⱼ in the Dᵢ its own free map

    uₑ: Wⱼ→Qⱼ at positive e                 vₑ: Qⱼ→Wⱼ at negative e.

Give the final slot its own v_out:Qᵣ→Wᵣ. Form at Y

    τ (v_out ((c[X] j) · (Q, Dᵢ(u,v) hᵢ))).                         (6)

Here τ a means applying its eliminations to a. The map on a domain transports W to Q. Recurse through an arrow by precomposition at the domain with reversed direction and postcomposition at the codomain. Reabstract a universal at a fresh variable, instantiate at that same variable, and leave local atoms alone. These maps specialize to identity with Q=W and all maps identity, by induction using both η rules.

Normalize by β and

    v_f (uₑ t) → t      whenever both endpoints concern the same Aⱼ. (7)

Record each ordered pair of positions used. This splits the maps in the [mixed calculation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d7e656ac85f59ccb36718c90e29715045f2c2b2d/notes/global-unfolding.md#arbitrary-carriers-with-values-arriving-in-the-other-direction) by occurrence. At leading term slots use the actual hᵢ with transport, so there is no extra constructor rule. Substitution of Q=W and identities simulates each step by at least one β step. Hence termination.

**The answer is already s[X] j up to ordinary βη.** Specializing the resulting normal form at W and identities must give that answer. Traverse the unspecialized form from its Q-free expected type, descending through introductions and ordinary neutral spines. All ordinary variables in scope there have Q-free types. If an ordinary head has no type operand mentioning Q, every term operand again has Q-free expected type. A u head is impossible at a Q-free type. A v head would have to be applied. Its argument at Q is neutral and cannot have head u by (7). Peel any further v heads there. This ends at an ordinary head with a type operand mentioning Q, since its declaration is Q-free and it reaches a Q atom.

Such an operand, also in the ordinary head case, survives specialization and β normalization. Outer introductions and ordinary neutral spines preserve it, and peeled identity wrappers only extend the innermost neutral spine. It becomes a compound or the free Y, never X. It cannot be erased by η shortening of a β-normal term, which at a type argument can only remove a bare locally bound variable. But the entire short target has only the type operand X. This proves the assertion and excludes any residual occurrence of the special maps. In particular it matters here that Ω is independent of X.

Consequently we may specialize Q=W, giving the maps **any** endomorphisms that compose to identity on the recorded pairs (in the order v_f ∘ uₑ). The same calculation still proves the answer. The map v_out must occur in a pair. Otherwise take it constantly o[Wᵣ] and the others identity. The result has head o after τ, impossible.

**Strict deletion.** Suppose a domain occurrence e never appears in a pair. Set its map constantly o[Wⱼ], all others identity. Walk from e upwards through result edges of arrows and through universals until reaching an arrow domain. Write D for that entire domain. It ends in Aⱼ, say D = ΠΞ.Aⱼ, where Π includes both kinds of binders. Delete this arrow, replacing D→B by B at that position of T to obtain T′. There are maps P:T→T′ and I₀:T′→T. At the deletion use

    P f = f (abstract Ξ. o[Aⱼ])                 I₀ b = λ_:D.b.

Lift both maps through the enclosing arrows and quantifiers by the structural rule above, exchanging P and I₀ in arrow domains. All abstractions use fresh names. Thus P ∘ I₀ = id by induction. Also I₀ ∘ P acts by resetting just that terminal occurrence to the constant. Indeed on D itself the structural map is the constant function returning the displayed abstraction, even if Ξ has further occurrences of Aⱼ. Their maps are identities. At D→B this is precomposition with that constant, and at every enclosing type it is the same structural lifting in either variance.

Hence applying I₀ (P (c[X] j)) to the **original** Ω returns s[X] j. To see the orientation, push this endomorphism through the leading abstractions. It acts on the corresponding argument hᵢ before c consumes it, exactly as in (6) specialized above. Abstract Y,s and use I₀ followed by Ω for d₀. The same c₀,d₁ construction as before gives a relaxed solution on strictly smaller T′. This contradicts minimality. This proof needs no claim that every surviving pair is individually necessary just because it fired. Instead, failure to use even one endpoint in any one complete normalization suffices to delete it.

The final atom is one v position. Every other v position is in a domain, and it may have local binders above it. Thus the signs asserted in the claim follow. Both statements are necessary conditions. In particular a used v_out can simply be a handler result. One cannot count it as a private value sent back.

### A deletion without o

There is a closed version for a nonterminal leading A occurring only **positively** in the term domains. In (6) vary just A. There are no v maps at it, hence no pairs. Use the same traversal, now specializing its Q to I and every u:W→I to the constant returning id (the inhabitant of I). The answer is unchanged. Here W is the old operand for A.

Drop the binder A. Delete each maximal arrow domain D ending in A, as above, without deleting its parent's result. Every occurrence is covered, because the terminal atom of T is different. Each deletion site D→B is positive in T, since D is negative in T. Equivalently an even number of enclosing arrow domains surrounds the arrow being removed.

Here are the closed projection and inclusion. At A=I project by supplying the constant abstraction ending in id at each deleted argument. Include by abstracting A again and ignoring every deleted argument at its original type. More precisely, below the binder A write S(U) for a surviving subtree before deletion at A=U and S′ for the new subtree. At positive positions define

    P : S(I)→S′                 I_U : S′→S(U),

and at negative ones reverse both arrows. At a deletion D→B use P f = P_B (f (abstract Ξ. id)) and I_U y = λ_:D(U).I_{U,B} y, recursing on the retained result B. Outside deletions use the arrow and universal rules. At the binder of A instantiate at I for P and abstract A for the inclusion. Lift through any earlier leading slots in order. This construction is well scoped since an earlier domain cannot mention A.

Now P after inclusion is identity at the new type. To supply the decoder's arguments, leave all other leading type operands unchanged. Drop the removed leading arguments. Transform each surviving hᵢ to its new domain by the negative-position I_W above if under A, and leave it unchanged otherwise. When P is evaluated on c[X] j at this new list, the arguments supplied to c are precisely the transports from W to I using the constant id. Indeed at a deleted domain the transport ignores its input and ends in id. At a surviving negative subtree use P after I_W (from S(W) to S(I)), and at a positive one use I_W after P (from S(I) to S(W)). These equations follow by the two arrow directions and fresh reabstraction. The decoder can therefore use the same tail τ, since the final atom is unchanged. This is again a strictly smaller carrier by the c₀,d₁ construction, this time with closed programs. With the opposite sign one would need to supply a value at the arbitrary bound A on inclusion. The proof with o may do this. This closed proof does not assume it.

## A simultaneous restriction at every binder

The leading calculation does not tell us what happens if the decoder inserts its whole carrier at a binder **inside** an argument. The following version works at every binder at once. It concerns arbitrary finite T and any actual (5), also in the relaxed case. The idea is to keep track of which side can still use a compound as a compound. Compare [the first entry argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d7e656ac85f59ccb36718c90e29715045f2c2b2d/notes/global-projection.md#the-first-entry-of-a-fresh-type-into-this-call). Here we also follow every nested argument of the returned map and every occurrence of each binder. No semantic assumptions are needed.

**Statement.** Take the isolated call with the encoder on side E and Ω on side D. In the calculation below there is a nonempty odd list of crossings for X and for **each binder of the returned T**, including inner and vacuous ones. Each letter names a universal binder of the interface T.

* X starts on E. The other lists start on D for a positive binder of the returned T and on E for a negative binder. Signs of binders are measured from the root. A letter going D to E is positive in the interface, and one going E to D is negative. Leading interface binders occur in none of these lists.
* For each occurrence of a returned variable, the **same list** is realized at that leaf. For each letter it uses an occurrence of that letter's binder with the required sign, measured from that binder's body. A positive leaf uses the list backwards, a negative one forwards. For X the input of j uses the list backwards, requiring a positive occurrence relative to each letter's body.
* All other marked transmissions still used after ordinary β reduction can be eliminated in matched pairs as below. In particular no unpaired transmission at a whole compound operand survives, **even at an internal binder**. In a minimum relaxed solution every atom position of the interface must occur either in the recorded pairs or in these surviving lists of leaf operations.

This is a statement about one decorated normalization of the equation at fresh variables. It does not forbid the later specialization of a surviving variable to an arbitrarily large compound. Nor does it bound the number of uses of a binder position.

### Separate copies of the syntax

Give each side its own ordinary type and term calculus. Each variable and ordinary type constructor belongs to one side. Ordinary arrows, universals and applications stay within their own side. Free X,j are on E, free Y,s on D. If o is allowed, use a separate copy on each side. Merging those copies cannot hide an o in the short answer. The only connection is the following explicit translation of the single cut. At a binder b of the interface add an opaque type expression q_b(U) of the **opposite** side to U, where U has the side of the party supplying the type at b. So q_b applied to an arrow is still opaque. Ordinary type substitution acts inside q, without opening it. At an occurrence e of that binder provide one of

    uₑ[U] : U → q_b(U)             vₑ[U] : q_b(U) → U.

These are operations on one argument with the displayed input and output types across the sides, never ordinary free functions. They are always fully applied. Use v at a positive occurrence relative to b's body and u at a negative one.

Translate an expression of the interface type from E to D as follows. At an arrow take an input on the receiving side, translate it backwards, apply the original expression and translate the answer forwards. At a universal b abstract a fresh variable A on the receiving side, instantiate the original expression at q_b(A), and continue on the body with those two images for its variable. At an atom use the indicated operation at A. This is well typed by induction, also when an arrow has reversed the direction several times. In particular u and v at one b have opposite directions. This expansion is just a typed way of marking a cut. Erasing the sides, all q's and the operations gives an ordinary η expansion at T. Apply it to c[X] j and use the original Ω on D.

Reduce by both β rules and

    v_f[U] (uₑ[U] t) → t                   at any one binder b.       (8)

Typing forces the same b and U when the two operations meet in that order. The q's are syntactically injective with disjoint images. Generated binders are renamed fresh and substitution descends into U. Each β step erases to a β step. Each extra step strictly shortens the decorated term between β steps, so termination follows from ordinary typed normalization. Do not contract u after v.

### Why no compound survives

Let N be any resulting normal form. Erasure is already β-normal. Indeed an ordinary elimination cannot have a u head as function, by opacity. A v consumes a term of opaque type, so cannot consume an introduction. Nor can it consume a u by (8). Peeling through more v's leads to an ordinary neutral head. Erasure of that chain is neutral and further eliminations only extend it. A u itself might contain an introduction, but it cannot be opened by any adjacent elimination. These statements apply under binders as well.

The η-short form of the erasure is s[X] j. Thus **every** type application operand left in N erases to a bare variable. A compound would survive η shortening of the β-normal erasure. Every such operand is therefore a sequence of q's on a variable. In fact all operations left are at such types too. Traverse from the expected type Y. The declarations in scope initially have no q. Maintain that any q in expected types or ordinary declarations surrounds only a sequence of q's on an atom. At introductions this is inherited. At ordinary heads it propagates to every argument by the operand observation. A u must return an opaque expected type, so its input also satisfies the restriction. At a chain of v's start from the innermost ordinary head. Its supplied type operands have the restriction and its declaration has it, so the opaque result does too. Peeling each outer q then gives an atom or another such opaque type. In particular no further ordinary eliminations can follow these v's. This proves the restriction throughout N.

### Reading the lists

At Y the only possible answer is headed by s with its type operand and one argument. A net sequence of operations on a bare Y would have to start from a type ending in Y. No q applied to Y can appear as the result of an ordinary head here. An operand erasing to the free Y would survive η. The only free head giving the required erasure is s and it returns Y directly. The supplied type must be a list of q's on X. Its starting side is E and its ending side D, giving the assertion for that operand.

Compare the argument of s to j, eta expanded. Here is the inductive detail that prevents losing an inner binder. At an ordinary arrow or universal, the expected type and the corresponding neutral to be copied are on opposite sides. No operation can connect compound types in N by the preceding paragraph. Thus an introduction is forced. An ordinary neutral at the expected type would have to have the same head as the neutral being copied, which is on the wrong side. Term introduction binds an argument on the expected side. Type introduction binds a fresh atom on that side. At the final atom there must be the indicated opposite head with its entire argument list, surrounded only by operations. This follows by comparing the β-normal erasures at the atom, with term arguments compared up to η. Each term argument recurses with the roles exchanged, since the variable just introduced and the domain of the opposite head are again on opposite sides. This is induction on the finite η expansion of the map. It also covers a binder whose variable has no leaves, since the opposite head still takes that type operand.

Each type operand at the opposite head must erase to the corresponding newly bound atom. The q list on it therefore crosses sides an odd number of times. The initial argument at X goes from the supplied tagged type back to X for j. For any binder inside T, the fresh variable and the type used at the opposite head remain exactly the two images of this **one** binder at all its leaves. On a positive leaf the result goes from the tagged atom to the plain one. The only possible chain consists of the corresponding v operations in reverse order. A u followed by a v would reduce by (8), and any remaining u at the end would leave a tag. In the opposite direction the chain consists of just the u operations in order. The signs follow. The leading interface binders were instantiated directly by Ω at operands with at most Y free. A q they supplied cannot occur in any of these lists. This argument does not use an injective assignment of different variables to different interface positions.

Finally, if an atom position appears in neither a contracted pair nor a surviving operation, erase its operation as the constant ending in o at the target atom, all others as identity. Every reduction still gives a conversion and the final answer is unchanged. Before reduction this is exactly the lifted deletion of the arrow domain ending at that position. It works even if the binder of the atom is inside the deleted domain, since the default abstracts that binder too. For the root result, resetting produces head o under the remaining eliminations and is impossible. The earlier descent proves the minimality assertion.

## Iteration is substitution on a finite alphabet

Use the expanded translation with no intermediate η reductions. Write Φ for the lists just obtained on T, including the position at each letter for each leaf. Write χ for the separate list on the hidden X, with the positive occurrence used at each letter. For a list write q_list for its successive type operations and v_list for the reverse sequence of v operations. Let M be the original cut translation. The normal form calculation just proved actually gives

    (M (c[X] j)) · Ω
       →* s[q_χ(X)] (λz. M_Φ (j (v_χ z))).                      (9)

Here M_Φ means exactly M with each q_b replaced by the q list of b, and each leaf operation by its list of operations. Forward u lists use forward order. This equality of the displayed expanded syntax up to renaming follows from the forced introductions in the reading argument. In particular M_Φ is not an arbitrary new term witnessing a retraction.

For any further replacement Ψ given by such lists, applying Ψ to the entire calculation gives another calculation. It acts inside operands and commutes with capture-avoiding substitution. It respects both sides because each letter has the required direction. A step (8) becomes a sequence of steps (8). The two lists have identical binder letters, even if all the endpoint positions differ, so the adjacent operations cancel one by one. Ordinary β steps still replay. In particular an operand that was a variable at a cancellation can later be an arbitrary compound. No claim of normality under such a specialization is needed.

Consequently after n iterations the cut can be M with the n-fold substitution Φⁿ. This is realizable in a **single** calculation with one original cut. In (9) put j constantly c[X′] j′. Supply for s the term which at the returned type Z and map k uses k (o[Z]) with the next Ω. This is typed on D, renaming the fresh variables of the next test and keeping the final answer type Y. It exposes the next cut M_Φ on the new input. Repeat finitely many times, ending with free s and a free last map. Only this test harness needs the auxiliary o. Substitution into a previous computation is sufficient, with no requirement that the β steps were taken in evaluator order. A constant map discards the extra v input. Thus the statement is about actual uses of the isolated call on nested encodings, not about a syntactic similarity of two recorded environments.

Take the set of all binder and atom positions of the interface T. Send any subset to the union of its Φ lists. Starting from all positions gives a descending sequence by monotonicity. The first step loses the leading binders and their leaves. It stabilizes on exactly the positions reachable **from** directed cycles of the list graph. Indeed an arbitrarily long predecessor path in a finite graph contains a cycle, and a path can start at any phase of a cycle. In particular the limit is nonempty, since all lists are nonempty. In the substituted computations any original pair at the leading result position is now realized by matched operations at nonleading binders. If its operand was a compound involving T, the replacements around that operand cannot make it a bare atom. So dropping leading labels alone does not eliminate the use of private compound types.

**Why this measure stops.** Even the carrier of (1) has a formal assignment passing the sign and common-list tests with idempotent substitution. Send the leading A to the inner binder D of Q. It is positive in T. Its occurrence in V(D,A) is positive relative to Q and that in A→D is negative. Send the A leaves to those two positions according to sign. Fix every other binder and leaf not bound by A. Use the binder X of H for χ and its positive occurrence through X→A. Thus every nonleading binder remains after arbitrarily many substitutions. This is an assignment of lists only. It is **not** the normalization of (1), which has no identity to justify (9). The missing implication would have to constrain the generation of those very lists by the two programs.

## Two controls against stronger inferences

### One family needing every leading position

Use the decoder from (1) at G(T) and the input C (pack[X] j₀), followed by independent Y,s, where

    j₀ x = C (pack[X] (λ_:X.E (l x)))                  l:X→B fresh.

The answer is s[X] j₀. The seven positions of the leading A are the results of the base and node slots, the result of r, the result of Q, the result of V, the input of A→D, and the final result. In (6) at W the actual pair type of this decoder, reset **any one** structural map there to the constant o[W]. The answer changes. At the final or node result the observation starts at o. At the result of Q or V the first map instead projects o. Resetting the input of A→D makes the node observed by the first map return the projection of o. The result of r is used by the second part of the node handler, and the base result is used on the inner leaf. Resetting either replaces that inner child by a projection of o under the recovered C and pack, distinguishable by injectivity. Resetting the additional U input in lift has the same loss at the first map. Thus all these resets fail **on the same family**, despite failure of the unrestricted open condition.

### Actual unpaired transmissions together with whole-carrier cancellations

For any finite closed S set

    H₀(S,R) = ∀Z.(Z→S)→R
    L(S,R) = ∀B.B→(B→H₀(S,R)→R)→R
    U = ∀R.L(S,R)→R
    open t[R] f = t[R] (ΛB.λb k.k b f)
    store₀[X] j[R] a = a[I] id (λ_ f.f[X] j)
    storeₙ₊₁[X] j[R] a = a[U] (storeₙ[X] j) (λt f.open t[R] f)
    read t[Y] s = open (open t[U] store₀)[Y] s.

Here j:X→S is arbitrary. Induction on n gives open (storeₙ[X] j)[R] f = f[X] j. Hence read (storeₙ[X] j)[Y] s = s[X] j. The leading choice of U is on D. At n positive the inner choice of U is on E. The inner return carries the previous store, which is used to recover the open map. These uses do not require any equations on unspecified pairs or any auxiliary assumptions.

For one marked cut and n=2 the two outer results and the B argument give three cancellations, all at the **entire** U, and all leaves of S and the input X give unpaired operations. In particular the private return is really used while no unpaired compound survives. The test fixes

    S = ∀A.∀N.(∀Z.(Z→A)→(A→Z)→A)→(A→A)→A.

This includes a vacuous binder, a negative inner binder and both signs. The counts are three pairs, nine surviving operations. Resetting any one of the fifteen positions to a constant with o changes the open answer. Stacking three marked identity expansions gives nine pairs and twenty-seven surviving operations. Stacking here tests the rules for lists of length greater than one. It is distinct from the recursive use proved in (9).

The quantifier on S matters. The map result is S, which occurs **properly inside** U. Taking S=U in this formula would require an infinite type. In particular one cannot claim a solution by using store at a different index. For example there is a direct attempt at the same-carrier test by taking a variant S=O→I. Write

    i z = store₀[I] (λ_.z)
    p t = λo:O.open t[I] (ΛX.λj.j (o[X]) o).

Then p (i z)=z on arbitrary z by η. Encoding with storeₙ[X] (p ∘ j) and decoding with G(i) after read gives s[X] (i ∘ p ∘ j) for j:X→U. This fails at a fresh j, since i (p (j x)) begins by an introduction applying a at I after the leading abstractions, while j x applied to fresh arguments has head j. This is exactly the reverse projection error.

## Evidence and limit

Run from this branch at the repository root.

    python3.12 -B experiments/overnight-return-r2/return.py

[Deterministic controls](../experiments/overnight-return-r2/return.py), Python 3.12.5, no seed. They import the [existing checker](../experiments/positive_encoding/check.py) at base c0528d54cdfe4ccf6264b2d40a42c41dff63802a, Git blob 6bf029285287336ae1f994bddf31c462a94987df. Local run with a 15 CPU-second ceiling and the checker's 20,000 contraction bound gave **69 comparisons, 3,465 cached contractions**. Both expressions and both normal forms are type checked in every comparison. The runs use D₀=P₀=I, concrete family depths 0–2, tag depths 0–3 and a two-level replay with each of the two needed levels damaged in turn. The closed C and R are also checked at empty context. Additional tests cover the component projection, both signs of deletion, the free callback modification, and the controls above.

The last test group represents each q_b(A) by a fresh tag type pointing to A and uses only the indicated operations there. It checks typing before and after rounds of β and pair reduction, counts surviving operations and compares the ordinary erasure. This is a finite check on the displayed examples. It does not implement an independent proof of the two-side invariant or a general decision procedure. No Lean verification.

The [later relative calculation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/77a3264b84496633632052ab2f66b500a40a70d7/notes/global-relative.md#keeping-the-whole-payload-in-the-finite-unfolding) tracks a different target containing a type operand Y. The nonescape argument here uses the short target s[X] j and independence of Ω from X. It cannot simply be applied to a target p[Y] f. The occurrence markings build on the [leading cancellation test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d7e656ac85f59ccb36718c90e29715045f2c2b2d/notes/global-cps.md#a-cancellation-test). The linked drafts are supporting arguments, outside this branch.

**Remaining obstruction.** Whole-carrier transmissions can be essential matched pairs. A count of the surviving positions can stabilize even after carrying the complete list of fresh slots along a cycle. The next question at c91a248 was whether a nonleading binder could supply its own fresh slot again **and** supply an ancestor's fresh slot in (9), while realizing all the intervening pairs. The idempotent assignment above needs precisely that reuse of D. A proof must use the contexts of the activations, since the labels, signs and unpaired lists alone permit it. The control with U rules out a shortcut simply banning a matched return of the entire type. Neither control is a one-map solution at its own carrier.

## Continuation · can a binder serve itself and its ancestor?

15 December 2026 · [#117 continuation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7728885938) on [c91a248](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c91a248d621ae94d818c7688ac4d74dfc57dc6a1). Ordinary draft. Keep the original general positive G, with both arrow-domain crossings.

**Conditional theorem.** If there is any closed one-map solution (5), then there is a finite closed carrier and a closed solution of the full G step on it in which **one and the same nonleading universal b supplies both its own fresh type and the outermost fresh result type a**. We may take a positive b and require both signs at its leaves relative to its body. Both sets of term arguments are recovered by the open identity. The same conclusion holds for a closed one-map solution with these repeated uses.

Here “supplies” means an actual transfer in the open calculation, not the occurrence of a compatible type in a program. Insert a single marked η expansion at the carrier cut. At the chosen b put one mark around the type operand, with the compensating operations on the leaves described below. In the first map at the step, the copy of the arbitrary child then takes a marked fresh operand at a and a marked fresh operand at b. Erase the marks to get the ordinary law. Neither the program text nor the input contains the distinguishing mark. The mark distinguishes a **position**, not just subformulas with equal types.

Thus a general prohibition of these repeated uses would give a negative answer to the original question. Conversely nonexistence would imply the prohibition. The theorem supplies no original solution. It need not preserve a given carrier, a minimum size, the programs, or a proposed bound on the length of a computation. It does not assume that the two type slots meet in one argument. We first track an actual traversal of a single comparison, including all its private substitutions. Then we close the iteration without o and check the full step.

### One marked operand

A useful ordinary interpretation of a mark is

    F(A) = (L→L)→A       i t = λ_:L→L.t       r w = w (λl:L.l),

at a new free type L. Thus r ∘ i = id. We may instead keep F opaque, with the two term operations i,r of the same signatures and a single reduction r(i t) → t. Write them fully applied. This device tracks the type operands before erasure. Erasing F,i,r gives ordinary syntax, never an extra conversion rule in System F. Both readings below work. Use F⁰,i⁰,r⁰ for identities and, at each higher index, insert a new outer layer and remove that layer first on the way back.

For a vector k of nonnegative integers at the quantifiers of a type V, let Hₖ:V→V be the expansion of [the two copies](#separate-copies-of-the-syntax) using F to depth k at each position. At ∀B abstract B on the receiving side and instantiate the source at Fᵏ B. At an arrow reverse on its domain and proceed forwards on its result. For a leaf of B take rᵏ if positive relative to its binder, iᵏ otherwise. Use identity on free atoms not being changed. The two sides are now ordinary terms using the same free parameters. In particular H₀ is the identity by the two η rules. No inverse i ∘ r is used.

For the opaque calculation, termination follows by erasing marks. β and η steps remain steps, and each intervening cancellation shortens syntax. On typed terms the extra cancellation preserves confluence. Disjoint redexes commute. A reduction inside the argument of a cancellation commutes with it. Under substitution the applied i,r pair remains a pair, so any copies can still be contracted. A cancellation inside an η body cannot spoil a freshness condition. The operations are primitives with their argument, so do not themselves constitute an ordinary application for η. The remaining local peaks are the usual typed βη ones. This also lets us inspect a head by β and cancellations before shortening. Equivalently, compare the short forms, opening each desired spine at fresh arguments. An operand Fᵏ A with k positive is never a bare bound variable removed by η.

### Getting an actual cycle

Use the [single list](#strict-descent-from-the-original-one-map-equation) and its decoder d t[Y] s = t · Ω. We may first move the terminal result binder of T to the very front. It has no free occurrence in any domain it moves across. Supplying the same slots in the two orders gives inverse maps by both η rules. Transfer (5) along them as in strict descent. Name this first binder a. It has the positive terminal occurrence. It also has a negative one by the necessary pair at v_out in (6)–(7), which did not use minimum size. To see this without assuming o, use o only in the attempted reset of an unused v_out. That reset would give an impossible equality on fresh variables.

Apply (9). For a binder t let wₜ be its nonempty list in order from the freshly introduced variable. Send t to its first letter f(t). This is a function on the finite set of binder **positions** of T. It preserves sign, sends no position to the leading spine and preserves the presence of either sign of leaf relative to the binder, by the common-list argument. Choose n≥1 at least the preperiod from a and divisible by the period. With b=fⁿ(a),

    fⁿ(a) = b = fⁿ(b).

So b is strictly under a, is positive and has both signs of leaf. For counts k put

    D(k)ₜ = sum of k over wₜ with repetitions
    l(k)  = sum of k over the hidden list χ.

Let e_b be 1 at b and 0 elsewhere. In Dⁿ(e_b) the counts at **both** a and b are at least 1. Indeed the n successive first letters give a path of length n in each case. This observation alone would give just a path in a graph. The following construction forces the paths in a single open reduction.

### Closing all the passes

Use two additional arguments after each original universal, inserted raw. Write U=T* for the resulting type. The second argument is the step witness for G. The first is an option to supply the next input without any falsity assumption.

    P(A) = ∀R.(A→R)→R→R
    K(A,Y) = ∀Z.(Z→A)→(Z→Y)→G(Z)→Y
    M(A) = ∀Y.K(A,Y)→Y→Y
    (∀A.B)* = ∀A.P(A)→M(A)→B*
    (B→C)* = B*→C*                      A* = A at a variable.

Use none[R] h y = y, some x[R] h y = h x and nil[Y] g y = y. At a map u:A→B use

    P(u) p[R] h y = p[R] (h ∘ u) y
    L(g,u)[Z] j = g[Z] (u ∘ j)
    M(u) m[Y] g y = m[Y] (L(g,u)) y.

Both actions respect identity and composition by βη even on free p,m. In particular they are exactly the structural transports for P and M at a positive occurrence of the argument. The variation at a hidden-type endpoint inside the step is accounted for by L.

Translate terms as in [the extra argument construction](global-one-map.md#carry-an-extra-argument-through-1). At type introduction bind both arguments and at a type application to a variable forward its two witnesses. At a written arrow or universal give none and nil. At the **symbolic** qₜ(A) use F to depth kₜ on A* and apply P(iᵏ) and M(iᵏ) to the witnesses for A. Translate the atom operations of (8) by iᵏ,rᵏ at that binder. Type substitution commutes with the translation, substituting the two witnesses with the type. This follows at variables by forwarding, at compounds because the root stays compound and at q by the recursive clause. Term substitution is ordinary. Thus both β steps are preserved. Type η uses two term η contractions too. Rule (8) is preserved since rᵏ ∘ iᵏ = id, including after arbitrary substitutions into A. When kₜ is zero the q clause still **forwards** the witnesses.

A translated cut at T is exactly Hₖ at U, putting zero on the newly inserted binders. Indeed each old type slot now supplies the two transported arguments above, and the other arrows and universals are structural. On the right of (9) successive letters act by composition, so counts become D(k). Let

    E₁[X] p m j = c*[X] p m j
    B₁(t,Y,h) = d* t[Y] none nil h,

where h : ∀Z.P(Z)→M(Z)→(Z→U)→Y. Translation of (9), erasing the side distinction, gives with l=l(k)

    B₁(Hₖ (E₁[X] p m j),Y,h)
      = h[Fˡ X] (P(iˡ) p) (M(iˡ) m) (H_{D(k)} ∘ j ∘ rˡ).       (10)

This is why the calculation must use the shared list at **every leaf**. A count obtained independently at individual occurrences would not justify the transport. The only marked syntax on the left comes from Hₖ. The translated closed c,d contain no such operations.

Now take I=∀R.R→R with its closed identity t₀. Define n finite stages, using a new name Bᵣ for the decoder at each stage. The result of each Eᵣ has type U.

    Eᵣ₊₁[X] p m j = E₁[I] (some t₀) nil (λ_:I.Eᵣ[X] p m j)
    fallback(h) = h[O] none nil (λw:O.w[U])
    Bᵣ₊₁(t,Y,h) = B₁(t,Y,
        ΛZ.λp m j.p[Y] (λz:Z.Bᵣ(j z,Y,h)) (fallback(h))).

This is an external finite iteration of definitions. No fixed point or witness at a free type is assumed. In (10) the intermediate option becomes some (iˡ t₀). Applying the returned function to that argument leaves H_{D(k)} applied to the next Eᵣ, because the intermediate map was constant. Thus (10) holds with Eₙ,Bₙ, Dⁿ(k) and l=l(Dⁿ⁻¹(k)). This is induction on n, **for every k**, with fresh data at the last layer. In particular it does not multiply the number of marked cuts. The outer cut is used once.

For the one-map programs take Eₙ[X] none nil j and Bₙ with h=ΛZ.λp m j.s[Z] j. At zero counts this gives (5) at U. At e_b it gives

    s[Fˡ X] (H_{Dⁿ(e_b)} ∘ j ∘ rˡ).

Thus even on the free map j the two positions are witnessed together. We next make the first map independent of this final change at X.

### Full open G step

Write k′=Dⁿ(k), J=H_{k′}. For independent Y,g:K(U,Y) form the closed operators by abstracting the displayed parameters.

    seed(g) = g[O] (λo:O.o[U]) (λo:O.o[Y]) (pack[O] id)
    R[Y] g t = Bₙ(t,Y, ΛZ.λp m j.m[Y] (L(g,j)) (seed(g)))
    method(p)[Y] g y = g[U] id (R[Y] g) p
    C p = Eₙ[U] none (method(p)) id.

Here pack[O] id : G(O). Define R before C. In the marked comparison with **free** p:G(U), (10) gives

    R[Y] g (Hₖ (C p))
      = method(p)[Y] (L(L(g,J ∘ rˡ),iˡ)) (seed(g))
      = g[U] J (R[Y] (L(g,J))) p.                                (11)

In the first equality the last supplied j was id. In the second use rˡ ∘ iˡ = id. Neither the recursive call nor the payload is replaced by a constant. At k=0, J=id and L(g,id)=g by both η rules, so this is the full source equation. For nonzero k even the argument of the recursive call can change. The marked equation is a test of the programs, **not** a proposed alternative law.

### Reading the two actual activations

At k=e_b the left of (11) contains one marked interface binder, not one at a. On the right inspect J at a fresh x:U and its independent leading arguments. At the neutral x the operand for a is F to positive depth on the fresh a variable. Follow the path of term arguments to the old b, opening each at independent fresh slots. At the corresponding neutral the operand for b is F to positive depth on its own **different** fresh variable. Indeed Hₖ is the explicit expansion. Each arrow argument is the reversed expansion on a fresh variable, and each reversed step uses the matching previously supplied types. Peeling i or r at a leaf exposes that neutral with its spine. No adjacent pair can erase one of these type operands. Type η cannot remove a compound operand. The transported P and M slots are extra arguments and do not replace any old slot.

For clarity about timing use the opaque reading. Trace head demands with delayed substitution, under an operation at an atom if needed, without reducing inside the arguments of a neutral until opening the selected argument. The **only** written type application introducing F in the entire left side is at b in the expansion H_{e_b}. There are also type annotations, but neither β rule ever uses an annotation as a type operand. Each use of this site has already received the local type at the preceding type introduction. Its operand is that assigned type with F around it. A copied expression retains the assignments made so far. At the first neutral the outer variable was already available and the inner one had not even been introduced by the test. Its later introduction is fresh for every such earlier assignment. The F on the inner variable must therefore come from another activation. In particular merely having two copies of one previously supplied type does not suffice. Erasing F and the leaf operations preserves these head substitutions and deletes only the bookkeeping, leaving the η-expanded carrier cut of the unmarked comparison. All conclusions refer to that syntactic calculation, with no assumption about an optimizer keeping the same reduction schedule.

The converse uses [necessity at G](global-one-map.md#necessity) directly. A full G recursor even without the repeated-use condition gives (5). This proves the claimed equivalence. The construction does not force the repeated binder to belong to the leading binder's dependency group. That distinction is important below.

### Open controls for the construction

Use the [reader](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/4874bcf0371d6bb4d4f919527df1a1c7fab6465b/notes/finite-specialisation.md#result) with empty telescope, writing fresh local names

    Q(A) = ∀B.(B→A)→(A→B)→B→A          V = ∀A.(Q(A)→A)→A.

The reader gives e,d:V→V with d(e z) = z on free z. Mark B to depth k and leave A unmarked in the middle. Direct calculation gives d(H_{0,k} (e z)) = H_{k,k} z. Indeed at fresh A and h, the first use opens B at A. The resulting expression starts

    rᵏ (z[Fᵏ A] (λq.iᵏ (h (move(q))))).

At B,f,g,w the moved argument is

    rᵏ (q[Fᵏ B] (iᵏ ∘ f ∘ rᵏ) (iᵏ ∘ g ∘ rᵏ) (iᵏ w)).

The r and i at the two types are distinct instances. This follows by the two projections of the reader's duplicated value and composition of its transports. The inner binder really can transmit both fresh arguments in an open self-retraction. But the leading choice in this example already uses the fresh A, whereas (5) fixes it **before** that slot is known.

[power.py](../experiments/overnight-return-r2/power.py) checks this formula, independently marks each position of the translated type, and removes each of the two expected marks separately. For a test of (10) and the last step put V₀=V and Vᵣ₊₁=G(Vᵣ). Take eᵣ,dᵣ by lifting e,d through r copies of G. Use

    cᵣ₊₁[X] j = pack[X] (eᵣ ∘ j)                  decoder dᵣ₊₁.

Each is a genuine open pair, but takes maps **into Vᵣ** and stores them in **Vᵣ₊₁**. Translate literally, close the intermediate stages by the option rule and test with a free map. Also mark the hidden indices so the intermediate options and final step have to change type. The last step check uses a free family of recursive functions on V₀*, since the final observation consumes Vₙ*. They cannot be identified in this test. With the ordinary F above, n=1,2,3 and k=1,2,3 on the reader, the script checked 38 comparisons in 6,712 cached contractions on Python 3.12.5. The checks include the failure of changing only the first map in the marked step.

### A dependent argument through two activations

Even the presence of a **single** input f:A→B involving both fresh types does not by itself force distinct binder positions. For a genuine split with a different target let

    S = ∀A.((∀B.(A→B)→A)→A)→A
    J(P,C,D) = ((D→P)→((C→D)→D)→D) × ((P→D)→C)
    W = ∀P R.(∀C.(∀D.J(P,C,D))→R)→R.

Use Church products and projections only on constructed values. Set C(P)=∀Z.(∀B.(P→B)→Z)→Z. Choose this C in the encoding of z:S at P,R. Supply to the handler the method

    m[D] = ⟨λg h.z[D] (λw.h (λc.c[D] (ΛB.λf.w[B] (f ∘ g)))),
             λf.ΛZ.λq.q[D] f⟩.

In the decoding at fresh A,h choose P=I→A, u a=λ_:I.a and v t=t t₀. Open W at P,A with handler

    ΛC.λm. fst(m[A]) u (λk.h (ΛB.λf.k (snd(m[B]) (f ∘ v)))).

The result is z[A] (λw.h (ΛB.λf.w[B] (f ∘ v ∘ u))), hence z[A] h on a free z. The D of m has been called twice. The earlier P is compound and private, yet essential to this calculation. Lifting the split through G gives open package recovery for S at G(W). It does not identify G(W) with S.

[activations.py](../experiments/overnight-return-r2/activations.py) also uses P=A and tests the same two calls with arbitrary new operations on D. Put Q(X)=L→X with fresh L and use free uₓ:X→Q(X), vₓ:Q(X)→X supplied as polymorphic variables. Insert a split on the earlier P. The marked answer at A,h is

    v_A (z[Q(A)] (λw.u_A (h (ΛB.λf.v_A (w[Q(B)] (u_B ∘ f ∘ v_A)))))).

This requires no equation on the free u,v. Resetting just the earlier P projection loses this answer. Both programs of the original split were checked at empty context. There were 12 comparisons, 546 cached contractions. Both scripts use the earlier checker and its 20,000 contraction bound. Run from the repository root with python3.12 -B followed by the script path. No search or random seed.

## Joint use with a leading binder

**Stronger theorem, ordinary draft.** Suppose (5) has any finite closed solution. Then there is a finite closed solution of the full G equation with all the following properties together.

* There is a leading result binder a and a positive inner binder b. The input at b includes an arbitrary function **from b to a**.
* In the open comparison at the first map, both a and b go first through the same public position b. Two activations are required. The leading callback goes through the first. The two term inputs of the inner spine each go through both, including a second use of the **earlier** activation after the fresh inner variable exists.
* The same programs give the open one-map test at **unchanged** X with the same joint transport on the result of j. No choice of closed test inputs is needed.

Conversely these properties include a full G solution, hence give (5). They impose no further condition on **existence**. This strengthens the [power construction](#continuation--can-a-binder-serve-itself-and-its-ancestor) in a different way. It uses a new carrier and deliberately inserts a return through another binder. It makes no claim about a smallest carrier. Below, a [separate exclusion](#a-restriction-on-recurrent-transfers) shows why the return matters. The question of existence remains open.

### Two transfers through one call

Use fresh local notation. For type parameters H,K,P,W define the following abbreviation for three **curried arguments**, with no tuple equation.

    E(B) = (B→H), (K→P→B), ((B→B)→W)
    L(B,D) = ∀H K P W Z. E(B) → (E(D) → Z) → Z
    N(B,R) = ∀D.(B→D)→(D→B)→L(B,D)→R
    V(B) = ∀R.N(B,R)→R
    Q(A) = ∀B.(B→A)→V(B)
    S(U) = ∀A.(Q(A)→U→A)→A.

Write a for A, b for B and d for D in this **outer** copy of Q. In particular a and b have positive sign and d has negative sign in S(U). Take I and its inhabitant t₀ as above. Write const x for the constant function with value x. Define

    l₀[B][H,K,P,W,Z] f g w k = k f g w
    q₀[A][B] f [R] h = h[B] id id (l₀[B]).

The term q₀[A] has type Q(A). At q:Q(Y), y:Y put δ[B]=q[B] (const y). When q=q₀[Y] the package δ[B] offers B and two identities. When **only b** is marked in the passage of q₀ to q, it offers D=F(B), i:B→D, r:D→B and the following l:L(B,D).

    l[H,K,P,W,Z] f g w k
      = k (f ∘ r) (λx p.i (g x p)) (λm:D→D.w (r ∘ m ∘ i)).     (12)

This follows by substituting into the structural transport at Q. In particular the ignored f of q₀ is unnecessary. The functions passed to l can carry the actual fresh arguments. If d alone is marked instead the same formula holds. Marking both gives first the b change, then the d change at that new type. The formulas compose by substitution. Thus one can use distinct opaque marks and read the order. No inverse law i ∘ r = id is required.

Here and below write “open δ[B] as D,i,r,l in u” for δ[B][T] (ΛD.λi r l.u), where T is the indicated result type **outside** the scope of D. To use l, write “pass (f,g,w) to l as (f',g',w') in u” for the displayed application in (12) with continuation λf' g' w'. These abbreviations always denote ordinary System F terms.

Let P(i,r):V(D)→V(B) be structural transport to B. Explicitly

    P(i,r) v [R] h = v[R] (ΛX.λm n l.h[X] (m ∘ i) (r ∘ n) l')
    l'[H,K,P,W,Z] f g w k
      = l[H,K,P,W,Z] (f ∘ r) (λx p.i (g x p)) (λs.w (r ∘ s ∘ i)) k.

Here m:D→X, n:X→D and l:L(D,X). In particular P(id,id) is identity even on a free package, by both η rules.

### How the fresh arguments travel

For z:S(U) define Jδ z at arbitrary A,k:Q(A)→U→A as follows. Both outer continuations have result A.

1. Open δ[A] as C,iₐ,rₐ,lₐ.
2. At H=A, K=Q(A), P=U, W=I pass (id, k, const t₀) to lₐ as (_, k', _).
3. Return rₐ (z[C] (λq:Q(C).λu:U.k' (move q) u)).

Here move q : Q(A). At arbitrary B, f:B→A, R, h:N(B,R) do the following. All continuations in this list have result R. Set W=N(B,R).

1. Open δ[B] as D,i,r,l.
2. At H=A,K=B,P=I pass (f, λx p.x, const h) to l as (f', _, w').
3. **Reuse lₐ**, now at H=A,K=D,P=I. Pass (id, λx p.f' x, const (w' id)) as (_, g'', w'').
4. Return P(i,r) (q[D] (λx.g'' x t₀)) [R] (w'' id).

The ignored variables have their full types. In particular the second occurrence of lₐ uses a parameter D unavailable at the first use. All the extra binders can be chosen away from all substitutions.

By (12), k' x u = iₐ (k x u), f'=f ∘ r, g'' x t₀=iₐ (f (r x)) and w'' id=h. Thus Jδ z is precisely the structural expansion at a and b together. In the unmarked case it is z. With one mark at the public b, write J for the expansion with one mark each at a and b. Then Jδ=J. This is an equation at entirely free z,A,k,B,f,R,h. It changes even the type operands. It is stronger than testing the composite on constructed callbacks.

One unconditional example is the split S(U) into S(S(U)) for **any** U. Send z to ΛY.λk.k (q₀[Y]) z. Decode t by t[S(U)] (λq z.Jδ z) with δ[B]=q[B] (const z). In the unmarked comparison the answer is z. Marking the b **outside the stored S(U)** gives J z. There is a second copy of S(U) in this example. It alone does not give (5).

### Closing the full equation under (5)

Use K and G from the original step and one raw extra argument as in [the one-map translation](global-one-map.md#carry-an-extra-argument-through-1). Its type is

    M(X) = ∀Y.K(S(X),Y)→Y→Y                   nil[Y] g y = y.

No translated T occurs inside this template. Put U=Tᵐ, S=S(U). The translated equation gives closed e and d with

    e : ∀X.M(X)→(X→U)→U
    d : U→∀Y.(∀X.M(X)→(X→U)→Y)→Y
    d (e[X] m j)[Y] h = h[X] m j.                                (13)

Indeed supply nil at the decoder's translated answer binder. The extra argument at X stays free. Equation (13) may then be specialized. It is the only hypothesis used below. Write pull(g,v)[Z] j = g[Z] (v ∘ j) for the step action from (11). Define

    promote(j) w [A] k = w[A] (λq x.k q (j x))
    seed(g) = g[O] (λo:O.o[S]) (λo:O.o[Y]) (pack[O] id)
    R[Y] g t = t[Y] (λq:Q(Y).λv:U.d v[Y]
        (ΛX.λm j.m[Y] (pull(g,Jδ ∘ promote(j))) (seed(g))))
        where δ[B]=q[B] (const (seed(g)))
    m(p)[Y] g y = g[S] id (R[Y] g) p
    C p [A] k = k (q₀[A]) (e[U] (m(p)) id).

Here j:X→U and promote(j):S(X)→S. Define R before m and C. Since promote(id) is identity by βη, applying (13) once gives

    R[Y] g (H_b (C p)) = g[S] J (R[Y] (pull(g,J))) p.                (14)

H_b denotes the single marked expansion at the outer b of S. In the unmarked case drop H_b and take J=id. Thus pull(g,J)=g and this is the full G equation with independent Y,g,p. In particular the unmarked recursive call uses **the very R defined here**. For the one-map comparison use C (pack[X] j) and the decoder from [necessity](global-one-map.md#necessity). The resulting marked answer at independent Y,s is

    s[X] (J ∘ j).                                                (15)

The step in that decoder ignores the recursive argument and maps the package by its first map. This explains the unchanged X. Nothing was assumed about j or its range.

### Which parts are actual activations?

The only marked position on the left is b in the outer Q. In (14) and (15) the K-argument supplied by the decoder to the method is built **on the decoder side**. Its first map is postcomposed there by Jδ. Thus the following order can be used even with the whole older interface still present. First expose the handler, leaving the given q as a free parameter of the decoder continuation until needed. Equation (13) is open in that continuation. At the free g the first map starts with Jδ on the decoder side. In the derived test the same postcomposition is applied to j. More explicitly, in the defining occurrence of g in pull(g,Jδ ∘ promote(j)) the first argument starts with Jδ, irrespective of the supplied map. Occurrences in seed have operand O and cannot give the required head at S. The decoder step for (15) uses the supplied first map outside the map of the package. This argument does not require erasing a passage of Jδ through a private type.

At a fresh input to this first map, first open the A,k spine. Before looking at z, δ[A] calls q at that very variable. With the cut expanded, q is the crossing of q₀ at Q. The operand at b is A. The continuation at d is immediately given this same type back, now twice tagged in the two-side calculation. The R of the package takes the chosen continuation result type and its paired operations cancel. The input k runs through lₐ before z is used. At the recovered k the first argument starts with move, applied to the supplied q of type Q(C). Open its spine at B,f,R,h. Before using that q, δ[B] makes a **new** call to the original method, with B as the operand at b. Its d again gives back this choice. The surviving f and h enter l on that second call, then lₐ of the original call. They do so as terms, not just as incidental names in types. For f the two slots used have forms B→H and K→P→B. For h the slots have form (B→B)→W, with the literal public B and with W specialized at N(B,R) of this external test.

In the unmarked reductions these transfers leave arbitrary k,f,h unchanged. With positions distinguished, the two transfer lists for a and b both start with **b,d**. The later letters need not be the same. For the unconditional example they are respectively the a and b of the stored copy. In the conditional case there can be further transfers through U. Erasing the decorations and wrappers gives the ordinary law. This is a claim about this traversal, without a demand that η shortening retain the extra calls as literal subexpressions.

Critically, the common prefix contains opposite directions. A proof that simply follows the first label in each list, even checking that the terms actually return through the two chosen activations, would count these uses as a recurrence. The hypothesis (5) cannot be discharged by this construction. The copy used to complete the transport is supplied by (13).

## A restriction on recurrent transfers

Here is a syntactic exclusion. It separates the direct use from a use followed by a return, including when the **term** actually takes both passages. In (5) assume a finite closed T and the full open identity, allowing o as before. Take the isolated call. If a leading variable A and a local variable B occur free in the same term domain of B's spine, **B cannot be its own sole transfer**. The restriction below applies to much longer paths. It uses no assumption about the rank or the size of any private instantiation.

Compare the [signed component calculation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/c3395cc7ec2cf9761dc975e66e2be12879961824/notes/global-pass-parents.md#counting-from-the-two-ends). The argument here uses the *order* of the transfers and only the argument expressions remaining at neutral heads. It also extracts actual open retractions on the route of an individual term. We give details since it would be wrong simply to use the term's route for its type.

### A calculation with new names on each opening

Use the two sides of (9), with the following delayed implementation of their expansion. Call the copy of T between the two programs public. Its result spine lists the universals and arrow inputs up to the terminal variable. Each arrow input is a child with its own spine, and so on. A pass opens one spine at **fresh exterior** type and term variables and exposes the required opposite head, without yet normalizing the arguments at that head. Start on the returned map in (5), giving it an independent input before opening T. Continue into any one of the arguments at that head, and repeat. For other splits the same calculation starts at the outside identity. At each pass the two versions of the exterior domain have opposite sides. At a child these sides exchange.

Keep a delayed conversion of a public domain as a single typed operation called a gate. It contains the expression being converted and the earlier choices in force at this occurrence of the domain. Write each such operation fully applied. At the start use the conversion of the whole public type. On demanding it, or a subsequent gate, proceed down its spine.

* At a type input U, allocate a **new** opaque type name t with assignment U, and pass t to the other side. The body on one side uses U, the other t. This is q(U) from (8) with a new symbol at this visit.
* At a term input pass the actual expression to the other side with a delayed gate at the literal public domain, using just the preceding assignments. A copied gate retains these assignments. Later demands of the copy get separate new names at any universals **inside** its domain.
* At the terminal do the indicated u or v, with the name from that actual binding. Resume a private suffix after v(u t') by the same rule (8). No equality between distinct opaque names is possible here.

For precision, one can treat each waiting gate as a fresh constant of type W₁→W₂ for the two instances of its public domain. Opening it with the pending spine makes the same term and type applications as the expansion. New type names introduced here are local to that expansion. Its outside type does not mention them. At a universal the receiving argument is already given before the fresh symbol is needed. This proves subject reduction of the implementation by the arrow and universal rules, retaining old names under substitution. Ordinary β steps need no change. Even a private compound received back after many other assignments resumes at its **own** type. The v waiting to open it requires its own name as input. At an unmatched u of the final answer the type underneath still erases to a bare exterior atom.

Equivalently, expand a gate only when it is on the head path. A demanded public arrow or universal has its next elimination because the goal of the head calculation is atomic. When waiting for a u the goal is the opaque name. At a surviving external head there is no pending private suffix by the ordinary η comparison. This is the [bare-operand argument](#why-no-compound-survives) applied up to that head. It uses only the disjointness and injectivity of the labels, so freshening them at uses is allowed. Erasing the gates, the new names back to their assignments and the operations gives ordinary weak head calculation, up to identity expansions. There are finitely many head steps. Between ordinary contractions each gate demand handles a finite prefix and on a bare transfer one can follow only earlier delayed arguments. Alternatively expand all current gates as in (8). A demand at a compound then contracts the expansion's first β redex. Atoms merely expose the already indicated operations.

In particular the still delayed conversions **inside an argument** of a surviving head are all gates at term inputs. The other part of a conversion was on the head path, never passed as an argument. Each gated expression is in the outer context of its creation. It cannot refer to a still bound local variable over its current occurrence, since the traversal did not reduce under an unapplied binder. This remains so on copying by capture-avoiding substitution. No corresponding assertion about arbitrary subterms is needed.

For a fresh exterior variable X, the type operand at the opposite head is a chain of new names on X. List the actual openings along it from X outwards as Pₓ. As in (9) this has odd length. The same two endpoints occur at every free occurrence of X in later exterior domains. This follows by induction on descent into children, which exchanges the two declarations. The whole chain was created during X's own pass. In particular no public leading opening is on such a chain in (5), since Ω has already supplied the public leading spine.

### Retyping one surviving argument

Let t be one term argument at a required head and f the independent input it must recover. Erasing the bookkeeping, t =βη f. Give every occurrence of an exterior term variable a distinct copy of the same type. Its short normal form is a single copy of f. Indeed merging free names creates no β or η redex. The contributing occurrence is thus well defined even if later reduction copies a subterm. Use ordinary syntax trees here, duplicating stored arguments when substituted.

Cut t at each **occurrence** of a delayed gate. This gives a tree of regions. The path from the root region to the region of the contributing f is denoted by P_f. Each of its edges is a surviving term gate. For each exterior name X in the domain of f make the following second tree.

* Its root is X. For each new opaque name tᵢ with assignment Uᵢ add one vertex for each occurrence of X in the **erasure** of Uᵢ, distinguished by its address within that erased type. Join it by an edge labelled i to the vertex giving that occurrence in Uᵢ. This parent is either X itself or the corresponding position of an older opaque name. Thus a private type with two X's can give two new vertices even if both have the same parent.
* Inside a region read an occurrence of X at its bare vertex if ordinary, otherwise at its position in the outermost opaque name. For example at the erased arrow inside an opaque name we use the corresponding two positions, not two independent interpretations of ordinary X in the same region.

Make a graph of pairs (region, vertex). At a gate from one region to another, take **each free public slot** i of its literal domain and each occurrence of X in the erasure of its actual choice Uᵢ. Join the matching pair on the tᵢ side to the parent pair on the Uᵢ side. This edge thus projects to the particular gate and the particular transfer i. Internal bound variables of the domain are untouched. Do this for all X under consideration, with disjoint vertex sets.

**Path claim.** For each X free in the recovered domain there is a walk in this graph from its endpoint at the required argument in the root region to its endpoint at the declaration of f in the contributing region.

To prove this, give each connected component a separate fresh type variable. In each region replace plain X by the variable at its vertex and each opaque name by its erased type with its indicated new variables, one per position as prescribed. The latter is one uniform substitution for this name throughout the region. It is legitimate even through nested universals, since the name was assigned only over exterior variables. Retype each exterior term copy by the same substitution. Inside the region ordinary typing is preserved. At every gate the two instantiated domains now coincide up to α. This is exactly what the graph edges impose, also for a compound assignment. Erase the gate. The gated expression has no dependency on enclosing local binders, as checked above. By induction this gives a single typed expression at the new root type. Merging the names gives back the earlier erasure, and hence the normal form is the same contributing copy of f. Its type must agree with the new root type position by position. This proves the claim.

There is a second consequence. For **each gate on P_f**, the freshly retyped domain of f retracts into that retyped gate type, in the context of the other copies. Use the gated subexpression abstracted over the contributing copy as inclusion. Replace this occurrence of the entire gated expression in the root term by a new argument to get the projection. The composite on a free input gives that input, by the separation of copies. Other exterior terms can be replaced by defaults with o if desired. In particular every gate on P_f has to carry every free type of f through a position connected as above. The walk may need other gates **off** P_f to witness that connection.

### An ordered condition

Fix a finite branch and a suffix of its passes. Retain as vertices the public type openings in that suffix. At each gate still present in any term argument exposed on the branch join all these vertices whose slots occur free in the gate's literal domain with these assignments. Take connected components, including singletons. A gate with such a vertex belongs to its component. Earlier bindings are fixed. One can even omit vertices whose erased assignments mention none of the exterior names introduced in this suffix. The argument below also works without the omission.

Write the component letters of a transfer chain in order and delete adjacent equal letters in pairs until none remain. The result is unique. Disjoint deletions commute and an overlap of three equal letters leaves the same single letter. Read the transfer from the decoder end to the encoder end throughout, reversing the actual list when needed.

**If two exterior variables introduced in the suffix occur free in the same term domain at an exposed spine, their reduced words agree.** Indeed use the graph walk above for each. One projection is a walk in the region tree. Deleting consecutive reversals gives exactly P_f. The other is a walk in the type tree. Its reduced path is exactly the chain between the two endpoints for X. For these X no edge on the walk can involve a type assignment earlier than X, by freshness. On each step the two projected letters are in the very same component. A reversal deletes equal letters. Thus both projected paths give the same reduced word. Reorienting both together when necessary proves the assertion. The graph uses only surviving arguments, but later gates can unite its components. Any such identification preserves the equality after reducing again.

Signed counts also agree, since adjacent deletions cancel an odd and an even position. The ordered condition retains more information. For example the words abcabcx and x have identical alternating counts for every letter but distinct reduced forms. This is a comparison of tests on words, not an assertion that those words come from a split.

### Which transfers cannot recur?

Use the [group graph](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/c3395cc7ec2cf9761dc975e66e2be12879961824/notes/global-dependence.md#a-finite-graph-of-choices). At each spine group nonvacuous local type slots by co-occurrence free in a single child, with transitive closure. A group G has an edge to a group H below it when a member of G occurs free in a child mentioning a member of H at H's spine. Write h(H) for the maximum number of groups on a path ending there, including H. Write h₀(H) for the same maximum avoiding all leading groups, zero at a leading group.

Fix a longest path G₁,…,Gₖ ending at the group of B. Follow the exterior branch to that spine. Take successive suffixes starting with the pass of each Gᵢ. For a fixed suffix all members of the remaining groups have the same reduced word by the preceding condition, using the child witnessing each link. Start with P_B in the **last** suffix. Reduce it. Project the remaining letters to the larger components of the preceding suffix, reduce again and repeat to the first suffix. Keep track of the actual transfer supplying each surviving letter. No transfer of P_B drops out of the vertex set on these enlargements. Each reduction has odd length before and after, so at least one transfer survives throughout.

For **every** such surviving transfer, at a public group H, one has

    h₀(H) ≥ k = h(group of B).                                    (16)

Here is the ancestry detail. Each public spine activation supplies its slots in one head visit. A gate below it keeps its exact ancestor assignments. All vertices joined by one gate are therefore on one branch of this public activation tree. A connected component has a shallowest activation, and all the participating slots there are in a single group. That group reaches the group of every vertex of the component, equality allowed. Indeed an edge of incidence joins comparable positions in one branch. At equal depth the variables lie in the same child. At different depths the earlier one is free in a child mentioning the later one. For a step back up towards the shallowest activation along such a link, consider the path already obtained down to the deeper vertex. At an intermediate spine the new variable occurs in the child leading downwards. If the path already visits that spine its group is the same by the common child. Otherwise the edge of the path skipping this spine has its source variable free in that very child, giving an edge into the new group. This proves the reachability by induction, including when different links use different gates. A singleton participating transfer is at a nonvacuous binder by the terminal comparison in (9).

For each suffix take the component containing the specified surviving transfer. These components nest. Its letter occurs in the reduced word for Gᵢ, so some transfer of Gᵢ is in the component. Its shallowest activation therefore belongs to the pass of Gᵢ, since an ancestor is chosen no later and this suffix starts there. Successive shallowest activations strictly descend, as their pass times strictly increase. The reachability just proved gives a group path of at least k positions ending at or reaching H. None is leading. This proves (16). It holds for **any** choices of the adjacent cancellations made in this order of suffixes.

If A is leading and occurs in a child mentioning a member of B's group, **every** path to that group avoiding the leading spine can be extended at its beginning by A's group. In fact at the first group the child leading to B contains A and some variable of that first group. For a one-group path use the stipulated child itself. Thus h(group of B) is strictly greater than h₀ there. This proves the exclusion, even for any surviving letter back to that group. More generally, selecting surviving transfers by (16) gives a nondecreasing h₀ along all selected edges, with a strict increase at each such joint use. No selected cycle can include it.

In the joint example the public b,d of each call are joined, for instance by the B→D input at d. For the two-transfer cancellation one can also use the surviving gates alone. The triple carrying a leading function uses B in its input gate and D in its output gate, joined by the shared parameter K of that call. For f the corresponding common parameter is H or K. The callback uses W. The two initial letters can therefore cancel. The separate stored copy completes the path in the concrete split. In (14) the part inside U must still do that work. A detached inner group may have h=h₀, and (16) does not exclude a cycle through it.

### Checks for joint use and the ordered condition

[paths.py](../experiments/overnight-return-r2/paths.py) opens gates with fresh type names on each demand. It splits free term occurrences, builds the region graph, type checks the recolored expressions and checks both projections of every indicated walk. For each gate on the actual term route it constructs inclusion and projection and checks the composite at a fresh input. The six runs use the two earlier dependent examples, the ordinary and translated readers, the identity, and the [three-transfer split](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/c3395cc7ec2cf9761dc975e66e2be12879961824/notes/global-pass-parents.md#controls-and-checks). Together they give 68 gate retractions and 102 paths. In the last example all four term arguments actually cross three times. Some of the other walks require gates outside the term route.

[joint.py](../experiments/overnight-return-r2/joint.py) checks the unconditional split at U=I. The two lists have the indicated first two positions followed by distinct positions in the stored copy. Their first two letters reduce together and the third is in a separate component. This is checked on the actual arguments. It checks the surviving k through three gates and f,h each through five, inspecting the literal free slots of those gates and the identities of the corresponding activations. Including the smaller arguments in the same calculation it checks 47 gate retractions and 65 paths. Both scripts also check the ordered condition on suffixes, with 273 and 716 comparisons respectively, including repeated comparisons at longer prefixes. Further tests put the mark at b, at d and at both, and drop each required mark in turn.

Two tests of (14) and (15) are deliberately different. First replace the storage type by the actual package ∀Y.(∀X.M(X)→(X→I)→Y)→Y. The constructor and observer then have **different carriers** and the recursive function at the smaller carrier is free. Second use one carrier, arbitrary abstract e,d at the types in (13), and the actual observer as recursive function. Expose exactly one instance of (13), verify both sides have the same type, replace this instance by the hypothesis and compare by ordinary βη. This is a **conditional check**, no extra rule in the normalizer. Both tests retain free g,p or X,Y,j,s. The marked checks reject leaving either the first argument or the recursive parameter unchanged.

Run each file separately with python3.12 -B as above. On 3.12.5 with an 18 CPU-second ceiling, 1,000 head iterations per pass, pass depth below 14 for the trace checks and the earlier 20,000 contraction limit, paths.py used 985 cached contractions. joint.py gave 49 comparisons in 5,515 cached contractions. No search, random seed, Lean proof or independent verification of the general arguments. A mark at a free type parameter now leaves it unchanged in power.py, needed for the abstract carrier test. The earlier closed examples still use the same rules.

**Limit.** The direct repetition is excluded under (16). Repetition through a return, even with the shared fresh input and both term routes, is as hard to exclude generally as (5) itself. An essential remaining case is a selected cycle whose groups have no such common child with a leading variable. The next test is whether those groups can supply their own open inputs *while* serving earlier arguments through the impredicative types chosen there.

## Detached descendants and actual private returns

15 December 2026 · [#117 follow-up](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7732001255) after [2eef562](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2eef56250a1ec1429e26a719374ab7d7c30215b7). Ordinary draft. This part does **not** require a child mentioning two different variables. It asks what happens to a later binder inside the recovered term argument, even when the earlier name is absent there. Compare the [extra-argument test for future slots](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/8ff04a0e813338017292a73119ac096d08e82ab5/notes/global-attachments.md#a-separate-type-at-each-crossing-even-on-repeated-use). Here the object held fixed is the actual argument **after** exposing the head. We need no expansion into separate public types for the different calls.

**Result.** In (5) take any deepest universal Y of T. On the branch to that fresh operand there must be an actual matched return through a previously chosen type, and a universal of this private type must carry Y on its way to the required operand. A type merely containing ∀ in some unused field does not suffice. The same applies to a sole transfer of any inner binder back to its own position. There is also a quantitative version for full G. If the public spines of T have maximum depth m, arbitrary full solutions on T would entail, for every n≥1, a single fresh variable in the comparison for Gⁿ(T) into T using at least

    2n / (2m−3)

different matched pairs in this way, for m≥2. Depth counts arrow domains. At m≤1 the comparison is impossible. The lower bound counts matches, **not distinct type assignments**. The example below explains the difference.

### Marking the actual use of a private type

Use the same head traversal, with delayed gates. At a cancellation v(u z) at a public choice i, put a record of that pair on the result z at the actual type Uᵢ. These records are identity operations. They can be run on the traversal without changing the public events or the ordinary β steps. The following rules make the precise meaning of “uses a match” unambiguous.

* A record at an arrow acts on the supplied argument in reverse and on the result forwards. At a universal it records passage of the type operand in reverse and continues on the body. Follow **only the written type at creation**. At occurrences of its bound variables stop, even when the subsequent substitution has a large type. Thus these operations are structural η expansions on demand. They act only when the indicated elimination is actually made.
* An occurrence of an already assigned opaque name is different. Keep the record there until that value returns. More explicitly a waiting vᵢ, followed inward by any records at its opaque name and then a matching uᵢ, resumes at Uᵢ with the old records **inside** the new pair. Multiple successive records compose in order. Read backwards on a reversal. In particular a bare public copy of a previous opaque name need not destroy a record. At a still free atom no type application is possible.
* For each fresh Y use just the provenance of the type operand at its required head. Ordinary substitutions of a bare variable keep its provenance. A public type transfer appends its own event. Traversal of a private recorded universal on a bare operand appends the records at that application to **this copy** of the operand. No compound can turn into a bare Y. Copies that do not supply the required operand contribute nothing. The public entries are exactly Pᵧ. Call a pair **used for Y** if present at least once among those private records.

These instructions can equivalently store each record as a list of bracketed pairs. A pair has an incoming terminal, any intervening records and an outgoing terminal. Reversal reverses the list and exchanges the two ends recursively. Reaching a previously assigned name and then its matching pair enlarges the list at the private type. At that point the underlying type is exactly what that older name stood for, including the assignments in force then. Thus the records only reach universals in the **actual erasure** of the corresponding choice. Inserted type arguments are never themselves searched for quantifiers. A private change of head can copy records and can discard them.

In more detail these added operations can be left at the head of an application until a slot is needed. At an arrow move a copy onto the unevaluated argument and one onto the result. At a universal move to the body with the same actual type application. At a waiting opaque name collect the operations until the matching u. Each step leaves the erasure of that application unchanged. No new ordinary continuation or free head has been added. The ordinary traversal is finite and a record pushed down a demanded type follows a finite original tree. Going through an opaque leaf either encounters an actual cancellation or ends at a bare atom. Older assignments are acyclic. This also describes how to keep the data without ever taking a β step inside an unrequested argument.

### Stop at an earlier argument

At an earlier exposed head choose the argument t recovering f that leads to Y. Stop just before opening this t. Use its region tree and P_f as [above](#retyping-one-surviving-argument). All later public openings along this continuation descend from occurrences of gates now in t. Indeed only a gate supplies new public gates. If it is copied, keep the pointer to this occurrence. The new exterior variables have no gates.

Give the gate occurrences in t separate letters, with the following identifications. For a pair **used for Y**, if its choice was made before this stop and its match takes place afterwards, identify the two letters containing its terminals. In this statement the two terminals are exposed after the stop. There is no pending v over a required neutral. No other identifications are needed. Project the public list Pᵧ to these letters. Read in the direction from the root of t towards the contributing f, reversing the whole list for a variable introduced on the opposite end.

**Projection lemma.** On deleting adjacent equal letters in pairs this projected list gives the reduced word of P_f. Furthermore each projected step joins the particular two reduced words of its gate's endpoints in the region tree. This holds even if Y is several arguments below f.

### Proof by labeling universals

Label each region by the reduced word from the root to it. Across a gate of letter g the word changes by appending g and reducing, in either direction. Give the ordinary syntax of each region this label. In particular every ∀ in its own ordinary types and every type introduction in its terms has this label. Labels of bound type variables used as **bare operands** start at their binders. A type elimination using a bare variable requires its label to be that of the eliminated universal. A compound operand has no such requirement. Each of its internal universals retains its own label.

Here is the typing detail for this bookkeeping. In type comparisons retain labels at universals, including those in domains, and ignore the provenance labels of occurrences of a bare variable. The latter are kept on type applications. Inside an ordinary abstraction all bare applications of its bound type variable have the binder's label. On type β with a bare operand that label is supplied. With a compound, a bare application using this variable becomes a compound application and its old label is unnecessary. Type substitutions inside compounds retain the labels of the inserted syntax. A newly inserted universal is thus used with its own label. Ordinary term β preserves the rules. These claims follow by induction on syntax, renaming under both binders. Old exterior free type variables may be treated as constants. Free term occurrences in different regions have their own labeled declarations. Use distinct copies as in the proof for t. The gate boundaries run over expressions independent of any still bound intervening local variables.

At a delayed gate the two sides of the literal public type are labeled by its two regions. At a public arrow use these labels exchanged for the argument. At a public universal a bare operand goes from the receiving region to the other, acquiring the new label at its new opaque name. From then on keep the chosen type **with its labels** on the supplying side and the opaque name on the other. Thus any choice made after the stop still has exactly one assigned type. All its terminal operations descend from this very gate, even after copies, with the original endpoints. On a public transfer in Pᵧ this is precisely the step along the edge labeled by the ancestor gate. In particular one cannot start the step at an unrelated region label.

One must also justify private movements between previously different regions. For an **old** choice i, on the supplying side use the actual type Uᵢ as written with the label of the current region, and on the other side use its old opaque name with that region's label. For this purpose distinguish copies of each old opaque name by region label in type comparisons. All appearances in the same region agree. Operations still waiting at the stop start locally with equal endpoint labels. A subsequent match at i can connect different labels. It must **not** silently identify two versions of Uᵢ.

More explicitly, allow a pending private record to change the labels of the two copies of its written type. Its data are a walk between those labels. Initially an old record already in t has the empty walk there. At a new match of an old choice, the u terminal goes from the supplying region to the opaque region by its gate letter. Each intervening record at the opaque name joins the next labels. The v terminal returns from the opaque region to the supplying one by its gate letter. The composition is a walk between the two supplying labels. Give the resulting private record at Uᵢ this walk. It converts exactly the two labeled copies of Uᵢ, including any older opaque names. A match at a choice **made after the stop** needs no label change. Its two ends belong to the same gate occurrence at the stop, and any records passing through its name can only come from choices made later still. An earlier written record stops when a later type is substituted at a bound variable. Thus records on such a new name cannot contain a change from an old choice. This last observation also follows inductively at each match, since a record at an assigned name can only have been created with that name already in scope.

These walks respect typing. At an arrow use the reversed walk on the argument. At a universal the type application is made on both sides with the identical raw operand. A bare operand changes its provenance label by the reverse walk. A compound keeps its internal labels on both sides. After substitution the operation on the body still converts the two copies on the written part, and the newly inserted pieces already agree. At an old opaque name the walk stays pending as above. At other variable leaves the two types coincide. This verifies the rules also for several successive copied records. It is a labeling of the given traversal, with no new equation between type expressions.

On the provenance of Y each private movement has **empty reduced word**. Its nonempty parts come from pairs matched after the stop at choices made before it. Every such pair in the movement is used for Y by definition. The two ends have the same letter under the specified identifications. Starting with the innermost pair cancels the entire walk. This argument ignores an application which receives Y and discards it. The same conclusion would not follow from giving arbitrary labels to transfers and treating all private substitutions as movements of length zero from the outset.

Finally, the argument t starts at the root label and the surviving f has its own region label. All universals in their two exterior domain types at this point are ordinary ones. The old exterior parameters erase to bare atoms and contribute no universal. Their corresponding child domains exchange roles at each pass. The same induction as in (9) gives these two endpoint labels for **every** subsequent exterior type slot, in the appropriate order. Splitting the old free terms cannot change the selected copy of f, by merging. Thus following Y's bare substitutions moves between precisely these two labels. Private movements have just been accounted for. The public events alone give the stated walk and reduced word.

### Charging a missed increase to a return

Take any split of finite closed U into finite closed T and a binder Y in U at depth d. Use the branch of d term arguments leading to it. Put a stop as above at each. Distinguish the creation of a gate when its argument was supplied from its later copies. The occurrence in a subsequent stop has a unique ancestor at every preceding stop. In particular every gate on the actual P_f was supplied **during that pass**. The term f was fresh then and a previously supplied argument could not contain it. Copying into a context with new binders cannot put f inside an old closed-over gate.

Reduce Pᵧ projected at the last stop, keeping the actual transfers for the remaining letters. Then project these to the preceding stop and reduce again, continuing backwards. For this calculation keep one fixed direction throughout, reversing the comparison with P_f when required. An identification at the later stop projects to either the same gate or an identification at the earlier stop. Indeed the pair used for Y is fixed on the original traversal. If its choice was made between stops both terminals descend from the earlier gate of that choice. If made before both stops the same pair identifies the two earlier letters. Thus the successive reductions give the required reduced word at each stop. Its length is odd. Pick any transfer e left at the end. The bounds below are for this surviving transfer. No depth claim is made for an arbitrarily chosen letter that was canceled.

At each stop the ancestor of e is in the same class as a gate on P_f. If that ancestor was supplied during the current pass there has been a strict increase in public depth from the preceding stop, or depth at least one at the first stop. Otherwise call this a missed increase. Along the links in its class some used match connects a gate supplied in this pass to one supplied earlier. The type choice at this match predates even the current pass, since it is retained by the old gate. If there are M missed increases, then

    depth(e) ≥ d − M.                                             (17)

For a matched pair p let r be the public depth of its assigning spine and u,v the depths of its two terminal visits. Put

    c(p) = u+v−2r−2    if both u,v > r,    and 0 otherwise.

It can account for at most c(p) missed increases. Indeed the first child gates of the assigning spine were already supplied in that same visit, before any pass for which this pair connects an old gate to a new one. Both terminals have to be below that spine. On their actual two paths there are at most u−r−1 and v−r−1 further gate births. A birth belongs to only one pass. This bounds the number of charges even when one matched return has several copies. The two distances from the binder have opposite parity by (8), so c(p) ≤ max(0,2m−3). In particular

    d ≤ depth(e) + sum c(p) over distinct pairs used for Y.        (18)

For (5) include **one extra stop** at the argument of s recovering j. Take the branch down the result of that map. There is at least one level of public depth already at the first stop. The single initial T conversion has been opened by Ω. The argument t of s contains only gates on proper domains. This first stop needs no assertion about when j became available. The remaining d stops use fresh inputs as before. The right hand side of (18) must therefore cover d+1. If e is at the original depth, at least one of the later increases must be missed. In particular this applies to any deepest Y and to any sole transfer back to Y. At a leading Y a sole transfer back was already impossible.

For a full G solution use the split G(T) into T given by necessity. Iterating the same pair with the action of G gives a split of Gⁿ(T) into T, by composition and both η laws. A binder of greatest universal depth d₀ in T is at depth d₀+2n in the source. Its e is at most d₀ deep, proving the stated bound. No auxiliary o or growing choice of body is needed. The leading answer variables of the n wrappers also have depths 0,2,…,2n−2. Applying (18) to each on this same branch gives a further sum of lower bounds on **incidences of pairs with variables**. One must not add these as distinct pairs without considering reuse.

### Why the qualification is necessary

Write Z(V)=∀A.(V→A)→A, F(A)=∀Y.Y→A and S=∀A.F(A)→A. Use

    T = ∀P.(∀Y.Y→P)→Z(Z(P))
    e p [P] u [R] h = p[R] (λz:S.h (ΛA.λv:P→A.z[A] (ΛY.λy.v (u[Y] y))))
    d t [R] f = t[S] pack [R] (λw.f (ΛA.λk:F(A).w[A] (λp:S.p[A] k)))
    pack[Y] y [A] k = k[Y] y.

These give Z(S) into T on a **free** p. Indeed v (u[Y] y) becomes k[Y] y. The public Y transfer comes from the first argument u, already supplied before A. The fresh k travels through the separate argument v. The choice P=S is shared. Its actual return supplies Y to a private universal, connecting the two gates. The same pair accounts for two missed increases here. A uniform one-pair-per-level count would be wrong.

[later.py](../experiments/overnight-return-r2/later.py) checks gate ancestry, the ordered reductions with real pair records, the endpoints of every step and the old and new gates at a missed increase. It puts a separate key on an occurrence of a bare type operand to track which private markings reach the required argument. Keys are erased before ordinary type checking. Two further variants pass through a second identity at a previously received opaque type. Both also open an additional quantified type. In one it never receives Y. In the other an actual application receives Y but ignores it before continuing by the supplying occurrence. Neither counts for that return. Nine cases, including the reader and joint tests, gave 86 comparisons with an earlier stop. Of these, 37 fail with all links removed. There were 2,042 cached contractions. These totals include repeated comparisons along a branch.

## One whole-carrier choice can serve arbitrarily many returns

This tests the remaining obstruction in (18). Even the demand for many returns for **one** later fresh variable is insufficient if the last payload is restricted. The following fixed closed programs give the open split Gⁿ(I) into one and the same T for every n. The initial public choice is always the whole T. The four maps and the choice P=T are fixed. The composite input types Gⁿ(I) grow with n. The difference from Gⁿ(T) is essential.

    I = ∀C.C→C                Z(P) = ∀A.(P→A)→A
    H(P) = ∀B.(B→Z(P))→P      T = ∀P.(I→P)→H(P)→Z(P).

Let t₀=ΛC.λx:C.x of type I. Define e₀:I→T, c:G(T)→T and, given l:P→T, join_l:Z(P)→T by

    e₀ i [R] b a [Y] k = k (b i)
    c p [R] b a [Y] k = p[Y] (ΛB.λj:B→T.k (a[B] (λx.j x [R] b a)))
    join_l w [R] b a [Y] k = w[Y] (λp:P.l p [R] b a [Y] k).

For l:P→T and r:G(T)→P put

    node(l,r)[B] f = r (pack[B] (λx.join_l (f x))) : P
    J₀ t = join_id (t[T] e₀ (node(id,c))).

Thus the first observation chooses exactly T. For a second observation use the Church triple W with fields I,T,G(T) and projections π₀,π₁,π₂. Take any fixed empty packet q₀=pack[O] (λx:O.x[T]). In order put

    b i = ⟨i,e₀ i,q₀⟩
    a = node(π₁, λq.⟨t₀,c q,q⟩)
    w t = t[W] b a
    J₁ t = join_{π₁} (w t)
    d₀ t [Y] y = w (J₀ t) [Y] (λv.π₀ v [Y] y)
    d t [Y] k = w (J₀ t) [Y] (λv.π₂ v [Y] k).

Here d₀:T→I and d:T→G(T). No projection law on an arbitrary triple is needed. On free i,p one has for both j=0,1

    Jⱼ (e₀ i) = e₀ i                      d₀ (e₀ i) = i
    Jⱼ (c p) = c (G(Jⱼ) p)                d (c p) = G(J₁ ∘ J₀) p.

Indeed in either rebuilding case the new packet at B has map x ↦ join_l (j x [P] b a), using the original j of p, so the map is exactly the chosen rebuilding applied after j. The projection π₁ of the constructed triple rebuilds with c, and π₂ gives the packet itself. At d use the equation for J₀ first, then that last projection. The leaf case uses just the displayed b or e₀.

Set eₙ₊₁=c ∘ G(eₙ) and dₙ₊₁=G(dₙ) ∘ d. Induction by the equations and functoriality gives

    J₀ ∘ eₙ = eₙ = J₁ ∘ eₙ                dₙ ∘ eₙ = id at Gⁿ(I).

This uses just one initial choice P=T, even in the actual traversal. At n=0 the observer calls J₀ on its input. At a positive level d is called on that input and every other observation is inside the lifted maps. Expanding d exposes the same J₀. Its one public call is t[T] e₀ (node(id,c)). The second leading universal is supplied with the **fresh exterior answer**, including at zero. Every nonleading quantified choice on the branch to the last I is also bare. To see this, at a positive layer c calls the free outer packet at that answer and passes its received variable B to the public node. The type Z(P) in the next field is opened on the next exterior answer. The two returns through T and the triple forward this answer unchanged by the definitions of join and the observer. This repeats down the selected child. At zero the public leaf takes the arbitrary I, opened at the final C. Equivalently expand one level of d (c p) as above, leaving the argument of join unevaluated until the next exterior head. Only the original P can therefore contribute a quantified private return. Since d₀ here names an observer, write d* for the maximum universal depth in the target. It is two. In Gⁿ(I) the last C is at depth 2n. By (18) the number of used matches at this **one** choice is unbounded, regardless of the precise counts in the probes.

At a free j:X→T, however, d (c (pack[X] j))[Y] s gives s[X] (J₁ ∘ J₀ ∘ j). At fresh inputs the neutral j x is first applied at T, whereas the open identity requires the fresh R. Thus even the necessary one-map identity fails. In fact **no constructor and recursor on this T** can work at G. In (16) the leading P and answer are in the same group. P reaches B by the child B→Z(P), and the inner answer of Z(P) by its domain P→A. The B in the former child is in a different input from P→A. There is no edge from B to that inner answer. The I binder is separate. Hence some group has h=2 and every off-leading group has h₀=1. This exclusion is specific to this carrier.

### Independent choices of the stored type

[levels.py](../experiments/overnight-return-r2/levels.py) also checks a finite variant. At a prescribed n use a Church tuple with fields Gⁱ(I) for 0≤i≤n as the initial P. Supply a leaf storing its input in field zero and fixed empty packets elsewhere. At w:Z(P) read zero by w[Y] (λp.π₀ p[Y] y) on fresh Y,y. Read i>0 by w[Y] (λp.πᵢ p[Y] k) on fresh Y,k. Use the node on f:B→Z(P) storing t₀ in field zero and pack[B] (λx.readᵢ (f x)) in field i+1. The matching decoder uses readₙ. Substitution into the displayed constructors proves this variant by induction as well. In an earlier test read₀ used w[I] π₀. It gave the right unmarked answer but introduced a second choice carrying C. The form above delays precisely that answer and uses the fresh Y.

For the fixed construction at n=0,1,2,3 and the tuple at 0,1,2,3,4, the script tested the entire split at a free input and the routes for every exterior type. All observed contributing pairs belonged to the first public choice. All other public operands erased to fresh exterior variables, including on the side branches. The table is a finite measurement.

| n | Depth of last C | Its public depth | Missed increases | Used pairs at C | Incidences over all variables |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 2 | 0 | 1 | 1 |
| 1 | 2 | 2 | 1 | 2 | 3 |
| 2 | 4 | 2 | 3 | 3 | 7 |
| 3 | 6 | 2 | 5 | 4 | 13 |
| 4, tuple only | 8 | 2 | 7 | 5 | 21 |

The fixed program tests include the two rebuildings, the observation of arbitrary free p and the failure at free X,j,Y,s. The programs are type checked in empty contexts. The run gave 19 comparisons and 5,332 cached contractions. Run later.py and levels.py separately with python3.12 -B under the same limits as paths.py. All of this is draft evidence, with no kernel verification.

**Remaining obstruction.** A selected recurrence now needs actual earlier returns carrying the later fresh operand. One type choice alone can pay arbitrarily often. The fixed programs do so by opening the final value at a prescribed type, and therefore fail on an arbitrary T. It remains to combine the need for returns with an independent obstruction to doing this at a terminal group of T itself, or to recover a completely free T by another construction. A count of activations, of used matches or of finite layer successes alone does not give that step.

## Two earlier returns at the whole carrier

15 December 2026 · [first test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7732641940) · [whole-carrier test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7733142021) · conditional theorem and ordinary proof, for the same fixed G.

In the b,d construction the first two transfers cancel in the ordered comparison. The fixed programs at the smaller payload never had to preserve a free value of their own carrier. We can require surviving local transfers together with an actual return of the full free value.

**Theorem.** If there is any closed solution of (5), there is a finite closed V with closed C,R satisfying the full open G law. There is a positive inner universal b under the leading result a of V. In the actual single call derived from this law one has all the following properties together.

* The fresh leading A and the later fresh B at b are supplied through distinct activations of this very b. The surviving callbacks of types U→A and Z→B go through the corresponding gates at V→A and Z→B, respectively. Here V=∀A.(U→A)→A and Z is an independent earlier variable at the inner spine. In the comparison restricted to choices mentioning the new variable in its own pass, each indicated activation is a singleton and survives reduction.
* At one fixed negative binder t above b there is a matched return with actual type V after erasure. This **one match** is used for every exterior universal of V, in the sense of the [private records](#marking-the-actual-use-of-a-private-type). A second match at t, again at V, uses the input terminal of the leading callback's b activation. It is used for every exterior universal below that callback, including B. The two matches have different terminals. This does not assert that all their ancestor choices are distinct.
* There is a uniform replacement test for the first private type. With R unchanged, replacing V there by D with maps α:V→D and β:D→V gives the full open law **if and only if** β ∘ α is identity at a free V. This is about one specified change of the programs. There is no assertion that V has no smaller retract presentation.

Conversely a full solution with these properties implies (5) by necessity. Thus a global prohibition of this combination would settle the existence question negatively. These are **new carriers**, without a minimality condition. In particular this does not force the same protection at every type occurrence of a smallest solution. The inputs here are separate. A and B do not occur free together in the local callback. The earlier [joint example](#joint-use-with-a-leading-binder) addresses a shared input. Neither construction forces a sole transfer back at that joint input.

### Start at the hidden type

In (9), follow the **first letter of χ**, then the first letter of the word of the resulting position, and so on. All these positions are negative. Choose n, a positive multiple of the eventual period long enough to be on the cycle after n steps counting the first letter of χ as one step. Let t be the position then reached. Use the [power construction](#closing-all-the-passes) at this n for the one-map programs there. The mark at t occurs with positive multiplicity both at the hidden type and at the copy of t. Indeed these counts are l(Dⁿ⁻¹(e_t)) and Dⁿ(e_t)_t in the notation of that construction. Each has at least the path just chosen, starting respectively at the hidden input and at t.

Choose the old single-list decoder before applying the power construction. The new decoder still starts by applying its argument to a single list. Expand the first B₁ in its definition. The old decoder started at the input with Ω, its translation still does so, and the subsequent stages are in the handler. The two marks therefore concern one comparison. At either of the two required fresh operands a mark can only come from the selected site, by the [actual activation argument](#reading-the-two-actual-activations). Equivalently apply the marked version of (9) to these new programs. Its counts at those two operands must be positive by uniqueness of the exposed neutral spines. The extra binders from the power construction do not change the sign of t.

Rename this new one-map carrier T. Use χ,w_s for **its** lists. Thus t occurs in both χ and w_t. In what follows write

    L(k) = sum of k_s over χ                D(k)_z = sum of k_s over w_z

for vectors k of marking counts on T, counting repetitions. For k=e_t the numbers L(k), L(D(k)) and D²(k)_t are all positive. D on vectors is unrelated to a type used for replacement.

### Two independent uses of one transmitted type

Put

    W(X) = ∀B.(X→B)→B
    W(j) w [B] h = w[B] (h ∘ j)
    i_X x [B] h = h x                     l_X w = w[X] id.

Thus l_X ∘ i_X is identity. No converse is used. Use K(X,Y) and the step action from (11), now written pull(g,j)[Z] f = g[Z] (j ∘ f). At each original universal insert the two raw arguments

    N(X) = ∀R.(W(X)→R)→R→R                M(X) = ∀R.K(X,R)→R→R
    (∀X.A)* = ∀X.N(X)→M(X)→A*.

Use none, some, nil as in (10), with some now taking a W(X). Let U=T*, V=W(U), i=i_U and l=l_U. Write b for the displayed B in W(t) inside the extra N(t) field of the chosen t. It has positive sign. The extra term field crosses one domain, and W(t) in N(t) crosses two more. The occurrence of t in the callback t→B is negative relative to t's binder. W uses its parameter positively, as does N, and the added field reverses sign. The same is true of the occurrence in the first map of K(t,R) inside M(t). These are two different, single occurrences.

Translate (5) by forwarding both arguments on variable operands, using none and nil on compounds, as in (10). Supply none and nil at the answer of the translated decoder. The resulting closed terms have

    E : ∀X.N(X)→M(X)→(X→U)→U
    d : U→∀Y.(∀X.N(X)→M(X)→(X→U)→Y)→Y
    d (E[X] n m j)[Y] h = h[X] n m j.                            (19)

Here X,Y,n,m,j,h remain independent, subject to their displayed types. The structural action of an endomorphism F of W(X) on n:N(X) replaces a continuation k by k ∘ F. Denote this by N[F] n. Likewise M[f] m for f:X→X replaces g by pull(g,f). Both preserve identity and composition by ordinary βη.

First split an arbitrary V through U. Take u₀ = E[O] none nil (λo:O.o[U]), v₀=i u₀ and define

    e v = E[V] (some (W(i) v)) nil l
    p u = d u[V] (ΛX.λn m j.n[V] (W(j)) v₀).

Then p (e v) = W(l) (W(i) v) = v at free v. The smaller U already has (5) by (19), using none and nil in E and ignoring them in the handler. This last claim needs more than the split p ∘ e by itself. The use of i,l only moves the callback's input. Replacing W(i) v by a reconstruction from l v is unjustified.

Now fix any closed D and maps α:V→D, β:D→V. For a closed constructor take closed maps. The calculation also works with extra parameters. In the next formulas a:G(V) denotes the payload. Define R before the method and constructor.

    seed(g)      = g[O] (λo:O.o[V]) (λo:O.o[Y]) (pack[O] id)
    h_g[X] n m j = m[Y] (pull(g,p ∘ j)) (seed(g))
    R[Y] g w     = w[Y] (λu:U.d u[Y] h_g)
    m_a[Y] h y   = h[V] α (R[Y] (pull(h,α))) a
    C_D a        = i (E[D] none m_a (e ∘ β)).

Here g:K(V,Y), h:K(D,Y), m_a:M(D). Using (19) at the method and at p ∘ e gives

    R[Y] g (C_D a) = g[V] (β ∘ α) (R[Y] (pull(g,β ∘ α))) a.         (20)

Hence β ∘ α = id suffices. Conversely compare the first term arguments at free g in the required law. This forces β ∘ α = id by open conversion. The recursor in (20) is exactly the one defined here. In particular take D=V and α=β=id for the rest of the proof and call the constructor C.

### Finding the two activations in the full law

Use two independent families of endomorphisms σ_X:W(X)→W(X) and ψ_X:X→X given by fixed terms with extra free parameters. Let H_k on U transport the N and M arguments of each original slot s by N[σ_X^{k_s}] and M[ψ_X^{k_s}]. Use ordinary structural transport elsewhere. The unmarked H is the identity. The marked form of (19) is

    d (H_k (E[X] n m j))[Y] h
      = h[X] (N[σ_X^{L(k)}] n) (M[ψ_X^{L(k)}] m) (H_{D(k)} ∘ j).    (21)

To check it directly, translate (9), merging the sides. Each q_s(A) now has underlying type A* and uses the two witnesses for A acted on by N[σ_{A*}^{k_s}] and M[ψ_{A*}^{k_s}]. Translate the original u,v operations by identity at A*. This preserves (8). The application at an original variable forwards the two witnesses. At an original compound the two defaults specialize unchanged. At a q the rule just stated commutes with substitution because the families are terms in their type parameter. Induct under both kinds of binder after fresh renaming. This gives type substitution with both witnesses, hence type β. Ordinary substitution is homomorphic. At type η the two added term abstractions first contract by term η. At the cut this is exactly H_k. In the result it acts once per letter at each binder. Only powers of the same operation at the same type have to be composed. This proves (21), including impredicative substitutions in either direction. It does not use naturality of a free polymorphic function.

Insert W(H_k) at V between C and R. Write r=L(k), h=L(D(k)), Q=H_{D²(k)}. Using (21) twice, once at each E, gives

    J = p ∘ H_{D(k)} ∘ e ∘ ψ_V^r
      = W(Q ∘ l) ∘ σ_V^h ∘ W(i) ∘ ψ_V^r
    R[Y] g (W(H_k) (C a)) = g[V] J (R[Y] (pull(g,J))) a.         (22)

There is no choice of a test step here. In particular the recursive parameter changes along with the first map. Next use the [necessity step](global-one-map.md#necessity) and C (pack[X] j) with fresh X,Y,j,s. The marked answer is

    s[X] (J ∘ j).                                                (23)

The decoder starts at its input with one list, by the displayed R. We use (23) for the actual two-sided traversal. This avoids treating the compound V in (22) as a bare operand. The calculation of (22) itself applies to the full law.

Take k=e_t. First let ψ be identity. Use σ_P to mark the result of W(P), retaining P in the mark. For instance at a fresh type L₀ put

    F(P,A) = (L₀→P→P)→A
    up x = λ_:L₀→P→P.x                    down z = z (λ_:L₀.λp:P.p)
    σ_P w[A] k₀ = down (w[F(P,A)] (up ∘ k₀)).

One can again keep F opaque with just down (up x) → x. Its two type arguments remain visible. F_P^h iterates the change on the second argument. At free v,A,k₀, (22) gives

    J v[A] k₀ = down^h (v[F_V^h A] (up^h ∘ k₀ ∘ Q)).

Here l ∘ i has canceled, with no change to the parent V recorded by F. At the inner b in Q the local input is n:N(Z) for a fresh Z of the old t spine. Its field receives N[σ_Z^{D²(k)_t}] n. Opening the continuation of n and then its W(Z) argument exposes F_Z^{D²(k)_t} B at fresh B. This is just the two reversals in N. The fresh callback there has type Z→B. The same two changes occur on the result of j in (23).

There is only one site introducing F on the left, at b in the added N(t). In particular neither of the uses of E writes F. Each layer seen at the required operand comes from a real visit at b as in [the power argument](#reading-the-two-actual-activations). Its parent erases to the **whole V** in the first case and to the independent Z in the second. Its own input erases respectively to A and B. Erasing the marks preserves the ordinary demands. The later B was unavailable at the earlier activation.

Apply the [argument graph](#retyping-one-surviving-argument) separately to each callback. For an indicated b visit the only term gate with that slot free in its literal domain is t→B at that visit, allowing copies. Its other slot t erases to a type containing none of the fresh result variable under consideration. Therefore, on the graph for that variable, every step over this gate projects to the indicated visit. Conversely every step at that visit uses such a gate. It occurs once in the type chain. The projection onto the term route must use such a gate an odd number of times. This proves actual passage of the contributing callbacks, including the first one of type U→A through V→A. In the ordered component comparison on the suffix starting at each new result, keep only choices mentioning that result. The indicated visit is a singleton by the same literal-domain check. Its letter cannot cancel. Enlarging the suffix to include other, older variables can join components. No assertion about survival under all such enlargements is needed here.

### When all later arguments need the very same match

First, at a stop in the [projection lemma](#stop-at-an-earlier-argument), suppose a gate on P_f has a single variable as its written domain. For **each** later fresh type on this continuation some used pair must have a terminal at this gate. Otherwise the gate occurrence has a singleton letter, occurring exactly once on the term path and nowhere on the projected public path. A variable gate has no public universal descendants. The two reduced words would differ. This observation alone could give different copies of the gate for different arguments.

Here is a stronger fact about a particular match. At its cancellation consider the input z just inside the supplying terminal. Its assigned type erases to a closed type D. The rest of the calculation includes the stack waiting for this value. Suppose that after giving the part inside z and the part outside separate copies of the old external names, the required neutral for the value being copied comes from **inside**, and the independent arguments of its closed type come from **outside**. This includes the origins of any type operands already given to the outside stack. Then the record of this match is used for **every** one of those exterior universal slots. Use the same head traversal on the respective argument branches after the match.

For detail, use the [labeling argument](#proof-by-labeling-universals) with two labels, inside and outside. At this instant label all of z inside and all of the surrounding stack outside, including the remaining pending operations. The new private record at the assigned type changes label. Any older records in the waiting operation start with no change. A preexisting public gate now lies entirely in one part and both ends get its label. Label old opaque names separately in the two parts, including earlier names in their assigned syntax. The new record converts precisely the two versions of the assigned type. Later public gates preserve label. On any later private match the label change is the sum modulo two of intervening changes at the opaque name, since each new terminal has equal endpoint labels. Hence any change requires the specified record. This also follows directly by retaining only that pair in the lists of markings. The rule at a bound variable stops before any newly substituted type.

For an exterior variable introduced before this instant, distinguish its earlier bare origins in the two parts too. Give earlier choices containing it their local versions in each part. This is consistent at the distinguished cut since D is closed. No old name containing that variable free can occur in the written assignment of this cut, even under another opaque name. Subsequent changes carrying this record through old names stay on written parts of the closed assignment, stopping at substitutions. Thus a bare occurrence with this earlier origin can change sides only at a recorded universal, just as for a variable introduced later. A compound operand cannot turn into it. One can rename old external declarations and their parameters together in the two parts because the boundary type is closed. This is a test of origins in the erased calculation. A leading bare operand A supplied earlier might already occur as the content of an opaque name on the outside. Its provenance starts there. Its appearance on the inside as an old name would have the separately renamed origin. The new record cannot join the two at a leaf erasing to A, by closedness. At a type application a bare operand can still pass through its recorded universal. Merging the names cannot introduce any new redex. At the surviving head the two versions of the exterior type have opposite labels. Their term inputs exchange roles at each descent. Following any one of their corresponding bare operands must therefore use the distinguished match. This proves the stronger fact. The separation of origins is important. A value assembled using surrounding arguments already available on both sides would need a further argument.

### Two applications of the fact

**The whole input.** Set σ to identity and use a fresh free ψ:∀P.P→P. Its only insertion site in the cut is the single t terminal in the first map inside M(t). Insert it on the supplying value before the operation u at that terminal. As t is negative this is the input to u, with the parent type chosen on the encoder side. In the ordinary erasure this is just the indicated postcomposition of the first map. Now (22) gives

    J v = W(Q) (ψ[V]^r v).

In (23) open the map at x and then at A,k₀. The first demand of ψ is at the head, at V. Its input is βη equal to ψ[V]^{r−1} (j x), and its remaining arguments are [A] and k₀ ∘ Q. Indeed the displayed answer has just this neutral spine. Earlier demanded ψ would have been a stuck head. At this occurrence the public terminal has matched, since its erasure is the closed compound V and cannot remain unpaired on the unmarked traversal. The output of the indicated u requires the waiting v at that choice. One can follow ordinary weak head reduction of the probe up to this first demand, ignoring the extra u and v operations. The marked site lies immediately inside its u. With the probe erased, the same steps lead to this supply, with a waiting v because the current goal erases to an atom. Equivalently pause on the input to u as it is about to return. Any old opaque names in the assignment are treated by the private record rule.

Set the remaining probes to identity. Up to this first demand this follows the same head substitutions. It gives the input j x and the outside stack [A] k₀ up to βη, since Q now acts by identity. Separate old names at this boundary. The two conversions still hold in their respective contexts by renaming, so the head j x comes from inside, and the arguments of its result V come from outside. The theorem about one match applies. This is one whole V supplied through the method terminal. In particular the result can be any free value by taking j constant **after** the open comparison.

**Below the leading callback.** This time take ψ to be identity and σ_P=W(φ[P]) for fresh φ:∀P.P→P. The only insertion site is now the t terminal in the input of the b callback inside N(t). Again insert it before u. By (22),

    J = W(Q ∘ l ∘ φ[V]^h ∘ i).

In (23) the successive heads down to the leading callback are s, j, k₀. In particular **no supplying terminal at this new site can have been demanded before k₀**. Such a demand would expose a free φ at the head, which cannot be bypassed. The probe can be erased for the rest of the argument. Unlike testing only the types of the gates, this rules out inspecting the input early.

Choose the gate on P_{k₀} proved above for an actual leading b transfer. Its written type is t→B. In the calculation opening the argument that recovers k₀, supply a fresh u:U. Follow the occurrence contributing the head k₀. Some copy of the selected gate enclosing that occurrence is demanded. Its inside expression was stored before u existed. Its result erases to the atom A, so it has just its one term input and no further ordinary elimination on its result. Waiting operations at that result can only cross a bare atom. Hence from this demand to the exposed k₀ the only way u can enter the inside calculation is in that supplied input. This input is wrapped in a gate at the terminal t belonging to this b activation. The preceding probe shows this terminal is still delayed when k₀ is exposed. All copies containing the contributing u in the argument of k₀ consequently have such a terminal above them. This reasoning chooses the residual leading to the required head. It need not assume a linear use of the original gate.

Stop at this argument recovering u. In its comparison at fresh U inputs follow the contributing u back through this terminal. Choose the copy actually opened to reach it. This is a supplying terminal at an assignment erasing to V, hence must match. The input inside that copy was stored before the U inputs were supplied. It cannot contain them. To check the origin condition split the copies of u at this instant. The required head comes from the chosen copy by construction. Its fresh arguments were all supplied outside, and splitting and remerging names preserves the head and the η comparison. The same match thus carries every universal of the recovered U, including the later B through its own occurrence in the written type. It is a different match from the method one because the supplying terminals belong to different fields. Both probes were separate tests of the **same unmarked** head traversal.

### Checks and limits of the whole-carrier argument

[parents.py](../experiments/overnight-return-r2/parents.py) first isolates the two ideas. The power test uses two genuinely different layers G(I), G²(I) and the [fixed target](#one-whole-carrier-choice-can-serve-arbitrarily-many-returns) with the tuple at depth three. At the second hidden choice the mark appears both there and at the inner index. Removing either fails at each positive count tested. A simpler one-method test uses M(X)=∀Y.K(W(X),Y)→Y→Y with the tuple at depth two. The method can directly accept W(j) in pull. Here the earlier parent is U. The two result transfers are single, each callback crosses one gate, and the same earlier match carries all 18 subsequent fresh operands. The probe reaches the observer, map and callback before its own head. Including the two controls below there were 20 comparisons and 2,567 cached contractions. There are 46 gate retractions in the callback trace.

**Try removing the origin condition.** Take I=∀C.C→C, U₀=∀A.(A→I)→A→I, and T₀=∀P.(U₀→P)→(P→U₀)→U₀. Decode t by t[U₀] id id. Both encoders below give the open identity on free z:U₀.

    e z [P] f g         = g (f z)
    e' z [P] f g [A] k a = g (f (ΛB.λl:B→I.λb:B.z[A] k a)) [A] k a.

There is one matched pair at U₀ in either case. In the first, that pair carries A, the answer variable of the final I, and the one inside k. In the second the fresh A is passed at the private universal but discarded there. The required A and k were already **inside** the cut. Only the final I variable is carried by the pair. The script checks both identities, all six incidences and the discarded application.

[whole.py](../experiments/overnight-return-r2/whole.py) uses both fields as in (19)–(23).

* At one abstract carrier, with the very R constructed in the proof, the script exposes the two uses of (19). It type checks each instance and replaces it explicitly, once on the outer head and once on the resulting first map at a fresh argument. It checks the step and derived observer calculations including open α,β. There is no new reduction rule in the normalizer. This part **assumes (19)**.
* Independently use the two real layers of the power test. The outer public carrier is W of the translated fixed target. The first map recovers a free value of V=W(U) with U the translation of G(I). These types **differ** and the recursive family at V is free. At this split it checks the whole replacement formula, identity at V and the larger choice W(V). A reset through I and the attempted inverse i ∘ l both fail. It checks (22) and (23) separately for the type mark and the two probes. Substituting U for V in the displayed type mark fails. The method probe receives the entire free value. The input probe receives its indicated injection after the callback head.
* In the actual unmarked map comparison each of A and B has one transfer and each callback crosses one gate. The leading callback has type U→A and crosses at V→A. The second has Z→B. The test uses identity of the recorded matches across branches. One return at V carries all 22 fresh operands of V. Another carries all 21 below A and comes from the recorded terminal on the route to U. There are 105 comparisons with earlier stops. The script gave 40 comparisons and 5,113 cached contractions.

The experiments use the limits and command for [paths.py](#checks-for-joint-use-and-the-ordered-condition), with each script run separately. In developing the tests the first expected mark stopped at the outer W instead of traversing its input too. The comparison rejected it. The explicit structural operation now descends into that input. The probe test also has to supply **all** the fresh arguments of U to expose its head under η. These checks concern specific programs. No finite check proves the power, labeling or conversion arguments for arbitrary T.

**What remains.** The construction is conditional on a finite closed one-map solution. It gives an equivalence of existence, not such a solution. It permits changing the carrier, and p ∘ e is itself a split through the smaller U. The unrestricted exclusion of repeated calls, even with the whole-value test (20) and actual common returns, would already have to exclude (5).

**Next falsifiable test.** Here i ∘ l fixes every C output because C ends in i, and l ∘ i = id_U. Does joint use with the two common returns force such a projection in general? More precisely, at a one-map carrier T seek smaller closed S and closed P:T→S, I:S→T with P ∘ I = id_S and I (P (c[X] j)) = c[X] j at independent X,j. Then P (c[X] (I ∘ f)) and G(P) ∘ d ∘ I solve (5) at S. A split in the other direction on arbitrary free T, with no control of the constructor outputs, does not give this argument. No necessity of the stated projection is proved here.

## Descending at a return of type ∀A.(U→A)→A

15 December 2026 · [projection test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7735355386) · draft ordinary arguments.

Take **any** finite closed U and V=W(U), as above. Use raw open βη throughout. Keep both η rules. Let i=i_U and l=l_U. Comparing outputs before and after i ∘ l is stronger than comparing the answers of a decoder.

**Theorem.** Any closed one-map solution (5) at V gives a closed solution of (5) at the strictly smaller U. More precisely, there is a closed δ:U→G(V) such that, at fresh A and k:U→A,

    c[X] j [A] k = k F(X,j,A,k)                F(X,j,A,k) : U
    δ (F(X,j,A,k)) [Y] s = s[X] j.                                 (24)

For any closed **full** G solution C,R at V, we can take a single δ with

    C a [A] k = k F(a,A,k)                     F(a,A,k) : U
    δ (F(a,A,k)) = a                                                (25)

on arbitrary free a:G(V). In particular the entire G(V) splits through U. The claims need no assumption on where the two matches occur. They use the shape of V. They do not turn the smaller one-map solution into a full recursor on U itself.

### Exposing the head

In (24) take [the isolated list](#strict-descent-from-the-original-one-map-equation) at V. It has form [M] K τ where M and all entries have just Y,s available. K:U→M and τ takes M to Y. In long normal form c[X] j [A] k must have head k or j. A head j would survive the supplied list and contradict the head s at Y.

For (25) a further argument matters. Work first at **free** Y,g:K(V,Y),t:V. Write B(t) for the long normal form of R[Y] g t at Y. If C a [A] k has head a, substituting C a for a demanded t leaves head a, even with further eliminations. Thus B cannot have head t. If it has head g, its first type operand is already V. Write H:V→Y for its second term argument. By the full law

    H[C a/t] = R[Y] g = λv:V.B(v).

H contains no free t. Otherwise take an occurrence with no other t-headed spine above it in the long normal form. It has at least the eliminations [D] L since the comparison is at an atom. It now has head a. All heads above it are unchanged, so this free a survives, which is impossible. But then H, a proper subterm of B(t), has the very same long normal form as λv:V.B(v). This contradicts finite size. These are the only possible heads of B. Hence C a [A] k has head k. A split decoder alone was not used for this head exclusion.

Use the [necessary decoder](global-one-map.md#necessity) D with D(C a)=a. Isolate one demanded C a as for (5), giving different free aᵢ to different demands. Identification of the aᵢ preserves short normal forms. Thus the surviving answer is aᵢ[Y] s for some i. At the head demand that introduced this aᵢ, close all other copies at pack[O] (λo:O.o[V]). Its list now has only Y,s free and gives (C a) · [M] K τ = a[Y] s.

### Keeping the callback independent

In either case put

    δ u [Y] s = (K u) · τ.

Consider (K F) · τ at Y with A,k **still independent** of Y,s. Substitution A:=M, k:=K gives the desired answer by the list calculation. Here is why the answer already holds before substitution.

At a comparison with an ordinary variable of A-free type, take long normal forms first. All surrounding declarations except k have A-free types. Open the ordinary type with fresh type and term variables down to its result atom. This atom is distinct from A. The head cannot be k, whose only atomic result is A. Every other head survives substitution. Its type operands have to become the fresh variables in the η expansion of the comparison variable. A compound cannot do this. A itself cannot do so either, since M was formed before any of those fresh variables. Hence all these operands were already the required ones. Every argument is now compared at an A-free type against the corresponding fresh variable. Continue down the finite expansion. This proves the comparison before substitution. It uses no assumption on the internal complexity of M or K.

At the initial result Y the same head reasoning applies. For s[X] j the operand must already be X because M cannot mention X. For a[Y] s even M=Y causes no ambiguity. The alternative a[A] with its term argument ends at A and has no further eliminations, whereas the comparison ends at Y. In either case the remaining argument comparison is exactly the ordinary variable case. This proves (24) and (25). No step changes an impredicative instantiation to a fresh variable by an inverse substitution.

In particular δ (l (c[X] j)) [Y] s = s[X] j, and δ (l (C a)) = a in the full case. One can replace l by

    l' w = w[D] L · τ'    where     (L u) · τ' = u

for any fixed closed such arguments, or simply use l. With l the smaller programs are

    c₀[X] f = l (c[X] (i ∘ f))                 d₀ = G(l) ∘ δ.

The check uses l ∘ i = id_U. U has five fewer type nodes than V, counting a variable, arrow and universal as one node each.

### What the standard projection can preserve

**Uniqueness.** If I:U→V and l ∘ I = id_U at free u:U then I=i. Extra parameters independent of the fresh arguments are harmless. Indeed in I u [A] k a head other than k would have to be u, since l (I u)=u. Starting at the closed U, reaching result A with head u requires some type operand containing A. After A:=U this operand is compound. It persists on that head even when the result U is further opened. This contradicts the fresh bare operands of η-expanded u. With head k write k B. Then B[U/A,id/k]=u and the ordinary variable comparison just proved gives B=u.

Thus for P=l the two requirements P ∘ I=id and I ∘ P fixing every output are equivalent to independence of F from A,k up to βη. Apply a free k to compare F with F specialized at U,id. Conversely this comparison suffices with I=i. In (20) it holds. The decoder conclusions (24) and (25) test only the part of F visible to δ.

### A test that defeats every section at l

Assume (19) from the two-return construction, with its marked evidence when testing the actual returns. Change only the outer constructor. For A,k as above put

    D₀(A)         = (U→A)→U
    z(A,k)        = E[D₀(A)] none nil (λq.q k)
    n(A,k)        = some (i_V (i z(A,k)))
    C⁺ a [A] k    = k (E[V] n(A,k) m_a e).                         (26)

Abstracting a gives a closed constructor. For the replacement test with α:V→D, β:D→V use some (W(α) (i_V (i z(A,k)))) in the D slot and keep the previous replacements in m_a and e. The whole calculation (20) is unchanged. Indeed h_g never inspects this **outer** N argument. In (21) it receives the transported n and still discards it. Thus (22) and (23) hold unchanged, including the tests with free ψ and φ. The same local argument for the two actual common matches applies. One can also put a free variable in place of the outer n in (21). No demand of it is possible before any of the indicated heads, since that neutral could not be passed over. The **inner** n in e is still inspected.

Yet even C⁺ (pack[X] j) is changed by i ∘ l. To see this apply both outputs to fresh A,k. Equality would give equality of the node inside k with the node at U,id. Apply the old p to each node. At the former (19) gives

    W(e) (i_V (i z(A,k))) = i (e (i z(A,k))).

Apply l, then p, then l to recover z(A,k). The same operations recover z(U,id) at the latter. These two values differ. Apply d of (19) at a fresh result L with the handler ΛX.λn m j.h[X] j for free h:∀X.(X→U)→L. The exposed operands D₀(A) and D₀(U) differ. Even at fixed A two independent k,k′ yield different map arguments. This did not use the payload. It works also for free a. By uniqueness **no** I with l ∘ I=id can fix the changed outputs after l.

This is a conditional construction from (19), and ultimately from (5) with the preceding marked construction. It disproves the inference to the standard projection within that hypothesis. It does not supply a finite carrier solving (5), or exclude other P.

### Two forms of any projection fixing the outputs

Here is a reduction with no restriction to P=l. Let S be any finite closed type, let P:V→S and I:S→V be closed and suppose P ∘ I=id_S. Use either family C r [A] k = k F(r,A,k) from (24) or (25), with r denoting the independent inputs in that family. Suppose I (P (C r)) = C r throughout. For isolation below S has a closed point. Use P on a closed constructor output, taking X=O and j=λx:O.x[V], or the corresponding packet.

**First form.** If I s [A] k has head k, write the argument as B(s,A,k). There is a closed P₀:U→S with

    P₀ (B(s,A,k)) = s
    B(P₀ (F(r,A′,k′)), A,k) = F(r,A,k)                              (27)

at *independent* choices A,k and A′,k′. Conversely (27) suffices, taking P=P₀ ∘ l and I s [A] k=k B(s,A,k). This result allows replacing P. It does not assert P=P₀ ∘ l.

To prove it open S on all its fresh leading arguments Σ down to the result variable Xᵣ. Isolate a single use in P (I s) · Σ = s · Σ, separating the s copies and closing all but the one giving the head as in (25). None of the elements of Σ can depend on those copies. The resulting list [M] K τ has only Σ free. Compare

    (K (B(s,A,k))) · τ     with     s · Σ.

After A:=M,k:=K the two are equal. Before substitution the result is Xᵣ, so k cannot head the comparison. The head must be s. A leading type operand becoming one of the fresh type slots could only be that very variable or A. In the latter case M is bare, hence τ empty and M=Xᵣ. This is the unique terminal slot of Σ. There cannot be an extra elimination at the head s since the specialized head has exactly Σ as its spine and ends at the atom Xᵣ. Supplying A at that terminal slot instead would end at A before substitution. This is impossible. All the original type slots are thus forced. Now compare each term slot by the ordinary variable argument above, using η inputs fresh even for M. Abstract Σ in (K u) · τ to get P₀ u. This gives the first equation of (27). Comparing the arguments at the free k in I (P (C r)) gives B(P(C r),A,k)=F(r,A,k). Applying P₀ gives P₀ (F(r,A,k))=P(C r) for every A,k. This proves the second equation.

**Second form.** Otherwise I s [A] k has head s. S then has exactly one leading universal and its variable is the result atom. Write S as the spine of arguments zᵢ:Dᵢ(A) and binder A ending at A, keeping their legal order. In particular any arguments before A have domains independent of A. Opening S at that spine, one has

    I s [A] k       = s · (A, Jᵢ(s,A,k))
    P t · (A,zᵢ)    = t[A] (K(t,A,zᵢ))
    Jᵢ(s,A,K(I s,A,zᵢ)) = zᵢ.                                      (28)

Indeed P t at the end of Σ must start at t to give the fresh s. A different head persists, and t cannot occur at a type slot. Since I s [A] k starts at s, all the leading type operands of s in this comparison come directly from I. No closed or compound operand can supply a fresh variable. Only A is available, so there is exactly one such operand and no tail. The term arguments must be the indicated variables. S has at least one term slot since it is inhabited. A term slot before A is actually impossible, as follows.

Open each Jᵢ on its own fresh spine Δᵢ before substituting k in (28). It must have head k. Otherwise its head persists and cannot be zᵢ. Consequently Dᵢ(A) ends at A and the term has form

    Jᵢ(s,A,k) · Δᵢ = k Lᵢ(s,A,k,Δᵢ).

In particular all term slots follow A. For fixed r,A set s₀=P(C r) and q(k)=K(C r,A,Jᵢ(s₀,A,k)). Output preservation requires

    q(k) (F(r,A,q(k))) = k (F(r,A,k)).                              (29)

Conversely (28) in this form and (29) give the required two identities by direct expansion. In the body K(t,A,zᵢ) u the head cannot be t. It would become s, blocking recovery of every zᵢ in (28). If its head is a zᵢ, there can be only that one slot. Dᵢ then has no leading universal because K has no access to Δᵢ's fresh variables at its type operands. The other possible head is u:U. In particular a proof limited to (27) would omit a real alternative.

**Control.** At U=∀X.X→X let 1=ΛX.λx:X.x. The same P below has two different sections, i and I′.

    P t [X] x = t[X] (λu:U.u[X] x)
    I′ s [A] k = s[A] (k 1).

Both composites with P reduce to the open identity. But l (I′ s) = s[U] 1, distinct from s. This illustrates the second form without a one-map solution. In particular uniqueness for l does not follow from P ∘ i=id alone.

### Checks for the projection test

[section.py](../experiments/overnight-return-r2/section.py) reruns the [whole.py](../experiments/overnight-return-r2/whole.py) two-layer controls with the extra field. For that finite check U is the translation of G(I), the outside type is W of the translated fixed target, and the recursive family is still free. The hidden type in z uses the actual outside callback and returns the translation of I. It packs the callback at that type. These choices allow direct testing **without** postulating (19) at equal carriers.

The check compares the projected and original outputs on the free payload and a fresh packet. It recovers the field, distinguishes different callbacks at fixed A, and checks that the original step and the derived observer still work, even after independently changing the callback inside the node. It also checks the two sections of the control P. Running `python3.12 -B experiments/overnight-return-r2/section.py` under the same limits as whole.py gave 53 comparisons and 7,058 cached contractions. The two matches again carried 22 and 21 fresh operands, with the two direct gates and 105 earlier projections. This checks the finite instances only. The equal-carrier claims use the ordinary arguments above.

### A normal form for the second projection

The answer variable in (28) cannot occur inside any argument of any Δᵢ. In particular the possible S in the second case are much more restricted than general second-order types. Every such S has form

    S = ∀Y.D₁(Y)→…→Dₘ(Y)→Y       Dᵢ(Y) = Δᵢ ⇒ Y                    (30)

where Δᵢ is a finite sequence of type binders and term inputs. The notation ⇒ keeps their order, with an arrow at a term input and ∀ at a type binder. A term input type can mention only the earlier type variables of its own sequence. The empty sequence is allowed. Write

    tagᵢ(Δᵢ) [Y] z₁ … zₘ = zᵢ · Δᵢ

using fresh variables in the displayed argument. There is a closed H:U→S with

    H (Lᵢ(s,A,k,Δᵢ)) = tagᵢ(Δᵢ)                                     (31)

at **arbitrary** s,A,k and all the fresh slots. We can replace P by

    P′ t [Y] z₁ … zₘ = t[Y] (λu:U.H u[Y] z₁ … zₘ).                   (32)

This gives P′ ∘ I=id_S, the very same P′(C r)=P(C r), and therefore the very same fixed outputs. Formula (31) only tests tags. It need not say H has a right inverse on all open S.

**Proof.** Expand the last equation of (28) at Δᵢ. Suppress the vector brackets around z.

    K(I s,A,z) (Lᵢ(s,A,K(I s,A,z),Δᵢ)) = zᵢ · Δᵢ.

The argument of K has type U, which is closed. Keep A,z,s and the fresh slots on the inside. Change the **outside** K to K(I s′,Y,z′) with independent fresh names. Before merging the names, the short normal form must already have the shape zⱼ · Δᵢ. Indeed merging free names does not introduce β or η reductions or change the head position. The head must be z′ᵢ by its result Y. All the Δᵢ slots are the originals since no copies of these names were introduced. The term slots type check both at A and at Y. This is possible only if A is absent from every input type, including occurrences under further binders. This proves (30).

Now keep the outside names fixed and replace the inner K(I s,A,z) by fresh k:U→A. Specializing k back gives z′ᵢ · Δᵢ. Treat even its answer type as freshly renamed before specialization. As in (24), a head k cannot appear at the demanded result Y. The type operands at z′ᵢ are fresh variables distinct from A, and the term operands are variable comparisons at types independent of A. Thus the equation already holds with the arbitrary k. Fix s′ at a closed point and abstract Y,z′ in the outer K applied to its argument. This defines H and proves (31).

For (32), apply P′ to I s. At each argument Jᵢ use (31) with k=λu.H u[Y] z. Opening on fresh Δᵢ gives exactly zᵢ · Δᵢ. Both η rules give P′(I s)=s. Then P′(C r)=P′(I(P(C r)))=P(C r). Conversely, (30) and (31) suffice for P′ ∘ I=id when I is defined by the first line of (28) with the displayed Jᵢ. For output preservation one still needs (29) with K(t,A,z)=λu.H u[A] z.

**One occupied branch.** At free inputs r write Qᵣ=P(C r). Its long normal form at fresh A,z has head a particular zᵢ. Indeed substituting J into Qᵣ[A] z gives k F(r,A,k). A free head from r would persist. Thus write

    Qᵣ[A] z = zᵢ · Θ(r,A,z).

Here Θ can use arbitrary type operands fitting the telescope Δᵢ. Put Θₖ=Θ(r,A,J(Qᵣ,A,k)). Then

    F(r,A,k) = Lᵢ(Qᵣ,A,k,Θₖ)        H (F(r,A,k)) = tagᵢ(Θₖ).       (33)

The first equality compares arguments at the free k. The second is (31) by substitution. In particular, to prove the second projection exists it suffices to give such an S,H,L and some Qᵣ with that head satisfying the first equality. This gives I Qᵣ = C r, and (32) gives P′(C r)=Qᵣ. The slot terms Θₖ can still depend on k. Erasing k in them without proof is not justified.

### A size consequence for the occupied branch

Write B≤D for closed retraction maps B→D→B with composite identity on a free B. In addition to the normal form result, one can extract a smaller split in some cases. This argument needs only a factorization of the one-map test. Assume a closed T solving (5), a closed S of form (30), closed terms Q[X] j:S, D:S→G(T) with D(Q[X] j)[Y] s=s[X] j, and S≤T. The question's projection gives these hypotheses with Q=P ∘ c and D=d ∘ I. One may take S=T when (30) is already the one-map carrier. Every such T has a closed point t₀=c[O] (λo.o[T]). It also admits a closed choice of its leading inputs. Use the prefix of its isolated list with Y specialized to the polymorphic identity type and s constantly the polymorphic identity.

**Freeze the branch.** Write Q[X] j [A] z = zᵢ · Θ(X,j,A,z). The same head follows by isolation in the factorization test, since head j could not give s. For the isolated list [M] K₁ … Kₘ τ, consider

    (Kᵢ · Θ(X,j,A,z)) · τ.

It equals s[X] j after A:=M, z:=K. The argument for (24) works for all the z at once. Each ends at A and cannot head a comparison at Y or a fresh local atom. The type argument X cannot come from M. Every argument in Δᵢ has type independent of A, apart from the supplied type slots. Thus before substitution the displayed term also equals s[X] j. Set A to the identity type and all z to ignore their slots and return the polymorphic identity. Write θ(X,j) for the resulting sequence.

The other branches may now be dropped for the purpose of a new one-map solution. The one-branch type Sᵢ is a retract of S. Include it by taking just zᵢ and project by handling the others with a fixed tag on branch i. A closed such tag is available from θ at O and λo.o[T]. The one-branch terms giving tagᵢ(θ(X,j)) and using the isolated Kᵢ,τ still pass the T test. For any B≤T, a passing T test through B gives (5) at B by precomposing the input with B→T and applying G(T→B) to the answer. Here and below this notation uses the actual maps of the split.

One may also discard all but one connected component of Δᵢ for this purpose. Connect a type slot to each term slot whose written domain mentions it. Give independent X,j to the different components of θ. Merging preserves short forms, so the answer already has the shape s[Xₐ] jₐ for one component a. Close the other components at the same defaults as before and retain just a. Deletion gives a retract of Sᵢ by ignoring the deleted arguments in one direction and supplying those closed choices in the other. This step does not say deletion fixes the old outputs.

**Several maps.** Suppose the occupied branch takes one or more fresh type slots Z₁,…,Zₕ and a finite list of term slots

    fᵥ : Z_{a₁}→…→Z_{aₙ}→Bᵥ

where n≥1 can vary with v, and every Bᵥ is closed. The type slots may be interleaved with the term slots in any well-formed order. Then for some v

    G(Bᵥ) ≤ S ≤ T ≤ Bᵥ.                                            (34)

In particular G(Bᵥ)≤Bᵥ, with |Bᵥ| strictly below |S|. For S=G(B) this states the whole-carrier split G(B)≤T≤B. Allowing several such branches does not avoid (34) if one of them is the occupied one.

**Proof.** Normalize (Kᵢ · (Z,f)) · τ at Y on the fresh generic slots. Only Y,s and these slots are free. It cannot have head fᵥ. Even its first input cannot be constructed. Otherwise specialize all Z to O, supply every f from its first argument by elimination, and take the closed choices for Y,s. This gives a closed O. Thus the head is s. Its type operand becomes X after substituting θ. It must already be some Zₚ, and θₚ is literally X. The generic answer is s[Zₚ] M with M:Zₚ→T.

Set Zₚ=X. Call a slot direct if all its input types are Zₚ. Every direct Bᵥ has a closed point by θ at the identity type with constant t₀, applied to copies of the polymorphic identity. Substitute just the direct slots of θ in M. Keep all other Z and slots generic. This is well typed. Open M at x:X and T's fresh leading inputs Σ ending at an atom L. The head of this partial answer must already be j. Indeed, a remaining fᵥ would require a term at some Z≠Zₚ. To refute that possibility set all those Z to O and provide the remaining f from one O input each. Take X to be the identity type, j constant t₀, x the polymorphic identity, and the closed choices for Y,s,Σ. This would again give a closed O. All other heads persist under the remaining specialization, which gives j x · Σ. This argument concerns the head only. It does not assume the inner arguments are already correct.

Now isolate the actual direct map call giving that j, as in the single-list proof. At each demanded direct f replace it with the corresponding term from θ using a new jᵣ:X→T. The head just proved comes from such a demand. Finish all other substitutions with separate copies. Identification does not change a short normal form, so the answer at this branch is jᵣ x · Σ. Close all other copies at constant t₀. Just before the selected demand its argument list was independent of jᵣ. It starts with n terms of type X, followed by a list taking Bᵥ to L.

Substitute jᵣ=λ_:X.t with t:T free. Replace the first n terms at the selected demand by **fresh** inputs of type X. This keeps the answer t · Σ. In detail, reinsert the old terms by substitution. Before doing so none of the new names at the atom X can head the required answer at L, or a subcomparison in the η expansion, since T and the fresh slots of Σ have no X. All other heads and all type operands persist. The ordinary variable comparison in (24) therefore applies recursively. Now set X to the identity type, the fresh inputs and x to the polymorphic identity and close Y,s. The selected map applied to these inputs is an encoder T→Bᵥ. The rest of the list abstracted over Σ gives Bᵥ→T. Their composite on free t is t by both η rules.

Finally encode a free packet b:G(Bᵥ) in S. At Y,z use b[Y] with the handler at Zₚ=Z and g:Z→Bᵥ that calls zᵢ. Supply all other type slots with O. Give fᵥ the map taking its n inputs and applying g to the first, fill the other direct slots with their constants and every remaining map by elimination of an O input. Decode by taking the Zₚ operand and sending λx.fᵥ x … x as the map. Ignore other branches with a fixed packet. On free b the two handlers cancel by both η rules. This proves (34). The three splits imply (5) at Bᵥ by first packing a fresh type and map. No field Bᵥ was assumed inhabited in advance.

### A different projection on a carrier with both returns

Here is a concrete second form. In this subsection write D for the carrier of (19), U=W(D) and V=W(U). At **any** such double W put

    P t [A] h = t[A] (λu:U.u[A] h)                I = W(i_D).       (35)

Thus P ∘ I=id_U on free U. In the second form above S=U, H=id_U, and L(s,A,k,d)=i_D d. For a constructor

    C a [A] k = k (i_D (B(a,A,k)))                B(a,A,k):D

let q(k)=λu:U.u[A] (k ∘ i_D). Direct calculation gives the exact test

    I (P (C a)) = C a     iff     B(a,A,q(k)) = B(a,A,k).            (36)

Compare at the free k and cancel i_D by l_D. This holds whenever B uses k only through k ∘ i_D, since q(k) ∘ i_D = k ∘ i_D. Such B can still depend on both A and k.

**Realizing the two returns conditionally.** Start at the very same (19) and (21) as before. The old e,p of that construction now have types e₀:U→D, p₀:D→U. To move the larger value define

    e v = E[V] (some (W(i_U) v)) nil (e₀ ∘ l_U)
    p d = decoder(d)[V] (ΛX.λn m j.n[V] (W(p₀ ∘ j)) v₀)

where decoder is the d of (19) on D and v₀ is a closed point. Then p ∘ e=id_V. In the definitions of seed,h_g,m_a in (20) use this p and the new V, with the identity replacement. Take

    R[Y] g t   = P t[Y] (λd:D.decoder(d)[Y] h_g)
    B(a,A,k)   = E[V] n(A,k) m_a e.

Consider two choices of n, at the **same** R. For the first take L=D, r=k ∘ i_D. For the second take L=U, r=k. Use

    J=(L→A)→D                 z=E[J] none nil (λf.f r)
    n(A,k)=some (i_V (i_U (i_D z))).

By (19), R[Y] g (C a) = g[V] id (R[Y] g) a on free Y,g,a in both cases. The βη calculation starts by applying P to C a and then the supplied continuation to B with k specialized accordingly. This change of n makes no difference to h_g. In fact R[Y] g (I(P t))=R[Y] g t on *every* free t by (35). The general replacement formula (20) also holds using W(α) on the argument of some.

The standard i_U ∘ l_U changes both constructors. Indeed one can recover z from B. Use decoder on B with the handler

    ΛX.λn m j.n[V] (l_V ∘ W(p ∘ j)) v₀.

Here the continuation takes W(X) to V. At this node j=e, so p ∘ j=id_V. This gives i_U (i_D z), then l_U and l_D give z. Applying decoder to z with an open handler displays J and λf.f r. In particular specializing A to U changes the displayed J. For the first choice (36) holds. For the second it fails since q(k) and k differ at free u:U. This tests **that** alternative projection on the second choice.

**Where the matches occur.** Use W(W(H_k)) at V, now with H_k acting at D. As in (22) the step has first map J′ and recursive argument R[Y] (pull(g,J′)). Writing r=L(k), h=L(D(k)), h′=L(D²(k)) with D on vectors as in (21), the three successive uses of (21) give

    J′ = p ∘ H_{D(k)} ∘ e ∘ ψ_V^r
       = W(J₀ ∘ l_U) ∘ σ_V^h ∘ W(i_U) ∘ ψ_V^r
    J₀ = p₀ ∘ H_{D²(k)} ∘ e₀
       = W(H_{D³(k)} ∘ l_D) ∘ σ_U^{h′} ∘ W(i_D).

For k=e_t the counts r,h,h′,D³(k)_t are all positive by the self and hidden paths at t. With the result marker the three fresh operands are now transferred at the same b via parents V, U and the local Z. Each has one gate in its own comparison, with the same literal-domain check as for (23). With ψ only the first stop is still at the whole V. With the callback input probe, at the leading A the head k₀ is again exposed before its input is inspected. The argument in [the two applications](#two-applications-of-the-fact) therefore gives the same two common matches at V. A possible further common match at U would require tracing past the earlier delayed inputs. Only the finite check below claims this third incidence. All these conclusions are unaffected by the two choices of n. They are conditional on the marked premises, including the origin checks as before.

### Keeping a bare callback in the first form

Return to U from (19), V=W(U), e,p of (20), and that R. Even retaining a **bare** k in normal form need not prevent a smaller projection. Here is a sufficient hypothesis on the extra field together with an explicit instance. Keep the carrier and recursor fixed.

Use Q a=E[V] none m_a e. The necessary decoder for (20) after i gives a closed δ:U→G(V) with δ(Q a)=a, by (20) at identity and the [necessary step](global-one-map.md#necessity). Suppose

    aux(s,A,k) : N(V)            read : U→U
    read (E[V] (aux(s,A,k)) m e) = s                                (37)

for **free** s:U and m:M(V). Define

    B(s,A,k)   = E[V] (aux(s,A,k)) m_{δ s} e
    C★ a [A] k = k (E[V] (aux(Q a,A,k)) m_a e)
    P t        = read (l t)                     I s [A] k = k B(s,A,k).

Then read (B(s,A,k))=s, P (C★ a)=Q a, and B(Q a,A,k) is exactly the node inside C★. Thus (27) holds with S=U, including every free payload. No converse Q ∘ δ=id_U is needed. The full step, the replacement test and both common returns are unchanged as for (26), since the only change from (20) is to the ignored argument. In the replacement test transport that argument by N acting via W(α), just as for (26).

Here is a uniform instance of (37). Let m′(s,A,k):M(U) be **any** term with the indicated variables. Write v₀=i u₀ for the closed point as above. Put

    b(s,A,k) = E[U] (some (i s)) m′(s,A,k) id
    aux(s,A,k) = some (i_V (i b(s,A,k)))
    unwrap(u)  = d u[V] (ΛX.λn m j.n[V] (l_V ∘ W(p ∘ j)) v₀)
    read(u)    = l (p (l (unwrap(u)))).

In aux the expression i b(s,A,k) means i applied to b(s,A,k). In (37), unwrap gives i applied to b, since p ∘ e=id_V. Then p applied to b gives i s by (19), proving (37). The term m′ can store k itself. For example, take J=(U→A)→U and

    m′(s,A,k)[Y] g y = g[J] (λf.f k) (λ_:J.y) (pack[O] (λo.o[J])).

To expose this field recover b by l after unwrap. Apply d to b with the handler at M(U) given by ΛX.λn m j.ΛY.λg y.m[Y] (pull(g,j)) y. This recovers m′ on the nose, so a free g exposes the bare callback under f. The standard projection fails again. These constructors use an extra copy of their code in the ignored field. The construction does **not** presume that the unmodified field of (26) contains that copy.

### Checks for (30)–(37)

* [diagonal.py](../experiments/overnight-return-r2/diagonal.py) uses three real layers on top of the translation of G(I) with the fixed tuple at depth four. The outer and input types differ, and the recursive family on the input is free. Both versions retain the step and the packet comparison, and both change under the standard projection. The projection in (35) fixes exactly the restricted version of these two tests. The recursor ignores the same projection on a free input. The run gave 21 comparisons and 1,892 cached contractions.
* Run the same script separately with `restricted` and `bare`. Each variant had three singleton transfers and the three direct callback gates at the same site. Two actual matches at V were used on 23 and 22 fresh operands. A third at U was used on 21. Both runs had 149 earlier projections and two split comparisons, with 1,027 cached contractions. When adding the third input I first checked its earlier origin in the first input's position. That test failed. It now checks position 1 for the input of the first callback and position 3 for the second, including the type, the terminal and the activation at the corresponding route.
* [stored.py](../experiments/overnight-return-r2/stored.py) tests the packet split of (34) with two hidden variables, an intervening term slot, a mixed map returning O, a repeated argument and an extra empty branch. Resetting the chosen map fails. For (37) the real layers of section.py have unequal types. Here the smaller code is the translation of the identity type I, with a split from I whose converse fails on a free code. A free φ:I→G(V) supplies the payload from that I, and the recursive family on V is free. The finite section can depend on φ. This checks (37) at arbitrary code and outer method, the section identity and its dependence on the stored copy. Resetting that copy keeps the step and breaks the new projection. The run gave 13 comparisons and 1,370 cached contractions.

Use `python3.12 -B` on each script separately, with the previous limits. These are tests of open conversions and origin arguments on particular terms. They do not instantiate the equal-carrier hypothesis or decide what all P,I at (26) can do.

## Can a smaller projection use the recursive method alone?

15 December 2026 · continuation of the [section test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7736678259). In this section ≤ still denotes a retraction verified on an arbitrary free value. The following is an ordinary syntactic argument. It concerns preservation of **free packet** outputs.

**Method obstruction.** Let V=W(U) for any finite closed inhabited U. Put

    K(V,Y)=∀Z.(Z→V)→(Z→Y)→G(Z)→Y
    M(V)=∀Y.K(V,Y)→Y→Y
    m(a)[Y] h y = h[V] id (r[Y] h) a                                (38)

where r:∀Y.K(V,Y)→V→Y is any closed term and a:G(V) is free. For every finite closed S and closed P:M(V)→S, I:S→M(V),

    P ∘ I=id_S   and   I(P(m(a)))=m(a)      imply     |S|≥|G(V)|=|V|+8.   (39)

No recursive law for r is needed. The type argument V and the identity at that argument are essential in the proof. It is insufficient that the original decoder can recover each m(a) through S. The first equality in (39) tests **all** s:S.

### Four facts about open identities

1. **Separate inputs.** In an open conversion to a variable, replace different occurrences of a free variable in the input by independent copies of the same type. If identifying them recovers the conversion, the new short normal form must already be the required variable or one of its copies. This works for simultaneous substitutions. It follows by preservation of short forms under identification of free names. In particular a decoder of a tuple on a free variable must recover that variable from one particular component, even when the other components use other copies. This argument allows the components to mention older parameters.

2. **Type size under isomorphism.** In a common context even with extra parameters, mutually inverse maps on fresh inputs give equal type sizes. Here is a proof also for finite tuples of inputs, with no tuple type needed. In long forms each output component of each map must have an input head. Any other head persists in one composite and contradicts the required fresh input. The two assignments of heads are inverse since the head of a long neutral remains the same under further eliminations. This pairs components. For each pair, compare the two lists of type operands at the paired heads. In both orders their substitution gives the fresh leading type slots, so these substitutions are inverse permutations. A compound or an older variable could not give a fresh slot. In particular there can be no further eliminations after the leading slots at either head. The leading term slots on the two sides now have inverse tuple maps. Indeed the term operands at the two heads give these maps by the two identity tests, after identifying the paired type slots. Fix one tuple of original inputs free as parameters and the other at its image. This gives **both** tests in the same context, since taking the image back gives the first tuple. Induct on total type size in the two lists, separately at each pair of heads. Passing to leading term domains strictly decreases it. Equal counts of leading arrows and universals, equal total sizes of their term domains and one terminal atom give equal sizes of the paired types. This proves the fact including the empty tuple.

3. **A fresh source of a map.** In a context independent of Z, add fresh Z and f:Z→V. If b:Z→V becomes id at Z:=V,f:=id then b=f already. Open b at a fresh x:Z and the fresh leading slots of V. In a long normal form every f has a first argument of atomic type Z. Substitution of id deletes just these applications. Each such argument remains neutral, by induction from its head, since only f is replaced and it always takes a neutral first argument. Consequently no other head or type operand on a surviving spine is lost to β. Compare at the η expansion of x:V after the substitution. Before substitution the head at the result must be f. Indeed x cannot yield the fresh result of V while x:Z, and any other unchanged head differs. The first input to f must itself be x. Another f-headed spine there would have to go from the closed V to Z, retaining a type operand containing Z. This becomes compound at V, impossible among the bare η operands of x. The remaining type operands and all arguments must already be the fresh ones. In the recursive variable comparisons all fresh declarations are Z-free. A head f could only expose x or a head with a surviving operand containing Z, neither of which gives the required fresh argument. This proves the assertion by both η laws. In particular the assertion permits arbitrary higher-order uses of f in b.

4. **Two impossible channels.** A free function V→V cannot be recovered through V→Y at fresh Y. Apply the recovered function to v:V and open at fresh A,k. The head at A before substituting the encoder would have to be the supplied channel, which ends at Y, impossible. This argument allows fixed extra parameters.

   Also V→V cannot be recovered through G(V) by closed maps. In the identity on f:V→V isolate one demand of the encoder as in (24), at output f v[A] k. Use fresh copies of f and close the others at id. This gives an encoder e and a list [M] H τ with only v,A,k free. The head of e f[Y] h is f or h. With head f its leading term operand b:V must specialize to v. The following type operand of f must specialize to A, so it is Y and M=A. At fresh Y,h the argument b still equals v by the ordinary comparison in (24), since h ends at Y and v has closed type. But b had no v. With head h, normalize H[Z] j · τ on fresh Z,j:Z→V. The head cannot be j. A term at Z here would give a closed O by setting Z=O, j to elimination, A to the polymorphic identity type, k constant at its point and v to a closed point. Any other head persists on supplying the two actual operands. It cannot be f, which could only come from j. This proves the second exclusion. It also applies with extra parameters which can all be closed simultaneously. It is specific to the source V→V. It would be false for all sources.

### A section starting at the step

Let Q a=P(m(a)). These terms distinguish independent a by the free h in (38). A closed point s₀:S is available by taking Q at an empty packet, written

    0_D = pack[O] (λo:O.o[D]) : G(D).

Inspect I s[Y] h y at fresh s,Y,h,y. A head y is impossible by (38). First suppose the head is h. The type operand is already V, since replacing s by Q a cannot change a type. Write the term operands as F(s,Y,h,y), R(s,Y,h,y), B(s,Y,h,y). At s=Q a they become id, r[Y] h and a.

Isolate one demanded I s in P(I s) · Σ = s · Σ with Σ the fresh slots of S. Its list is [M] H b τ. Give the inputs s in F,R,B separate copies. The head s · Σ must come from B. Otherwise specializing the selected copy to Q a and the others to s₀ would recover Q a independently of a. Now hold the other two copies fixed. In the resulting comparison, inside B alone restore independent Y,h,y in place of M,H,b. The separation in (27) applies. Both h and y end at Y, and if M is a bare slot it is the terminal slot of Σ because τ takes M to that result. Thus the comparison still returns s · Σ. Close Y,h,y at the polymorphic identity type and constant terms. This gives B₀:S→G(V) and a left inverse L from the remaining context. But B₀(Q a)=a too. Thus L=Q and S is isomorphic to G(V), larger than V by fact 2.

### A section starting at its input

Otherwise I s[Y] h y has head s. The head proof of (28) applies, replacing the outer callback by h,y. There is just one leading type slot Y in S. All its term slots zⱼ:Dⱼ(Y) end at Y, since each supplying Jⱼ must have head h or y on its own fresh slots. The slots therefore all follow Y. With vectors implicit, we can take

    I s[Y] h y = s[Y] J(s,Y,h,y)
    P t[Y] z   = t[Y] H y₀
    J(s,Y,H,y₀) = z.                                               (40)

Here H:K(V,Y), y₀:Y have only Y,z free. Indeed the first demand of t in P gives the surviving s immediately. Give other occurrences separate inputs in the identity test and close them at I s₀. The new projection still has P I=id, so it has the same Q because I Q=m.

Consider H[Z] f g b at generic Z,f:Z→V,g:Z→Y,b:G(Z). Neither f nor g can head it. Even their first input is unavailable by closing Z=O, b=0_O, Y the identity type and all z constant. A head b would give head a in Q a[Y] z. This persists on passing J in place of z, contradicting head h in m(a). Thus H has head one of the z, say zᵢ. Write Δ for the slots of Dᵢ(Y). Then Jᵢ on Δ must start at h, since Q a supplied J has to give (38).

In the test Jᵢ(s,Y,H,y₀) · Δ = zᵢ · Δ, the type operands at zᵢ come directly from H. They must become distinct fresh variables. H has only Y,Z available and Y is fixed. Hence either Δ has no type slot or it has exactly one. In the latter case H must supply Z there, and Jᵢ must give h that very fresh slot as its type argument. In the former case Jᵢ must give h the closed type V by testing (38). This accounts also for a type slot after some term slots.

Write L(Z,f,g,b) for the vector of term operands at zᵢ in H. Write F(s,Z,d), R(s,Z,d), B(s,Z,d) for the three term arguments given to h in Jᵢ on the slots with term vector d, substituting H,y₀ for h,y after seeing these arguments. Use Z=V only if Δ has no type slot, and otherwise arbitrary Z. In this notation (40) gives

    L(Z, F(s,Z,d), R(s,Z,d), B(s,Z,d)) = d.                        (41)

Put ρ=r[Y] H and d(a)=L(V,id,ρ,a). Evaluating I(Q a) and then setting h=H,y=y₀, the slots supplied to Q a become z by (40). Comparing at the exposed h **before** specializing h gives

    (F,R,B)(Q a,V,d(a)) = (id,ρ,a).                                (42)

All equalities are at independent Y,z. In particular some component dⱼ(a) depends on a, since Q a[Y] z has head zᵢ with precisely these term operands and its type operands are fixed.

### No hidden slot

If Δ has no type slot, take such a j. In the j-th component of (41) separate the inputs (s,d) across F,R,B. Fact 1 says the answer is exactly the j-th field from one copy. It cannot be from F. Specialize that copy to (Q a,d(a)) and the others to (Q 0_V,d(0_V)). By (42) the output would be dⱼ(0_V), contradicting the choice of j. The same argument excludes R. Holding F and R fixed at the empty case now gives

    dⱼ(B(s,V,d)) = dⱼ^{in},

where the right side means the supplied j-th field of the arbitrary vector d. In B(Q a,V,d(a))=a give Q and each field its own a. The result must be the copy in field j by applying dⱼ and using its dependence on a. Close the others at 0_V. This makes dⱼ:G(V)→type(field j) an isomorphism, in the context Y,z. By fact 2 that field alone is larger than V.

### One hidden slot

Let Z denote this slot. Set s₀=Q 0_V and at arbitrary f:Z→V put

    d*(f) = L(Z,f,ρ ∘ f,0_Z).

By (42), F(s₀,Z,d*(f)) becomes id at Z=V,f=id. Fact 3 makes it f already. Give independent copies of f to both occurrences in every field d* of this identity. By fact 1 a single copy is returned. A copy through ρ ∘ f is impossible by fact 4 at Z=V. Thus the copy is the first map in one field j.

Write D(Z,Y) for its type. In particular Z→V retracts through D(Z,Y), allowing Y,z and an arbitrary default f₀:Z→V for the other copies. Such a default exists since V has a closed point. Now specialize Z=V and choose default id. Let d⁰=d(0_V), let d⁰[j:=w] replace field j by w, and put

    L₀(f)=Lⱼ(V,f,ρ,0_V)                   π(w)=F(s₀,V,d⁰[j:=w]).

The separated identity says π(L₀(f))=f for free f:V→V. In (41) at s₀,V,d⁰[j:=w] separate the w inputs across F,R,B. The selected copy cannot be from R or B. Otherwise D(V,Y) and hence V→V would retract through V→Y or G(V). For the latter exclusion close Y at the identity type and each z at a constant. Thus the copy is from F. Set the two others to d⁰ⱼ. By (42) this gives L₀(π(w))=w.

Consequently |D(V,Y)|=|V→V|=2|V|+1 by fact 2. Each free occurrence of Z adds |V|−1 nodes when replaced by V. Two occurrences would mean exactly three written nodes and D(Z,Y)=Z→Z. More occurrences already exceed 2|V|+1 since V=W(U). At **fresh** Z the retraction of Z→V through Z→Z is impossible. At x:Z and fresh V arguments the result is a fresh atom distinct from Z. A decoder on a formal Z→Z could never start there to yield the required free function head. Hence the written field has at least |V|+2 nodes. The surrounding ∀Y, its term argument and result, the inner ∀Z and the arrow and result at this field add at least six. This proves (39).

### Sharpness and the other field

**The hidden case costs at least |V|+18.** In this case (41) and (42) also hold at Z=V. Apply the no-hidden-slot argument to them there. At a field k whose dₖ(a) varies with a we obtain |Dₖ(V,Y)|=|G(V)|=|V|+8. It is a different field from j, whose size at V is 2|V|+1. Indeed |V|≥9 because a closed inhabited U has size at least four. With two free occurrences of Z the size at V would already be at least 2|V|+1. Thus |Dₖ(Z,Y)|≥9. This adds ten nodes including its arrow.

Both bounds are attained.

* Take S=G(V), I a=m(a). Take P t=t[G(V)] (ΛZ.λf g b.G(f) b) 0_V. Then P(I a)=a on a free packet. This also proves the required fixed-output equation.
* For the hidden case take S=∀Y.(∀Z.(Z→V)→G(Z)→Y)→Y. For I s[Y] h y call s[Y] on the handler ΛZ.λf b.h[Z] f ((r[Y] h) ∘ f) b. For P t[Y] z call t[Y] on ΛZ.λf g b.z[Z] f b and the default z[O] (λo.o[V]) 0_O. Then P I returns each z on all its own open inputs, and I(P(m(a)))=m(a). This S has |V|+18 nodes.

### Consequence and limit for the two returns

In (26) take any A,k. Writing m_a as m(a) with r=R, the map

    T_{A,k}(m) = E[V] n(A,k) m e

has a left inverse on **all** m. At u:U call d u[M(V)] with the handler ΛX.λn m j.ΛY.λh y.m[Y] (pull(h,p ∘ j)) y. Call this inverse Dₘ. Then Dₘ(T_{A,k}(m))=m by (19) and p ∘ e=id_V. In particular a re-embedding of the first form (27) cannot simply take B(s,A,k)=T_{A,k}(b(s,A,k)). Indeed fix A at the identity type and k at the constant point. The proposed section gives maps P₀ ∘ T_{A,k} and b(−,A,k) satisfying both conditions of (39). The second condition follows by applying Dₘ to B(Q a,A,k)=T_{A,k}(m(a)).

There is a more general obstruction. Suppose at even **one** fixed closed A,k the section B(s,A,k) is built by a fixed term from b(s):M(V) and finitely many other closed-type inputs wᵢ(s). Suppose b(Q a)=m(a) and all wᵢ(Q a) are independent of a. Here Q a=P(C a). Arbitrary binders internal to each input may be abstracted as part of its type. Give the inputs independent copies of s in P₀(B(s,A,k))=s. Fact 1 gives one selected input. It cannot be any wᵢ, by setting the selected copy to Q a. Freeze all other copies at Q 0_V. This gives a left inverse of b on free s and b(Q a)=m(a), exactly the forbidden (39) when S is smaller than V. In (37) the extra field **does** carry the payload. This explains why it avoids the obstruction.

For arbitrary P,I fixing (26), composing them with this encoding and decoding need only give the identity on m(a). In particular P₀ ∘ T_{A,k} ∘ Dₘ ∘ B(−,A,k) fixes Q a in the first form. It need not be the identity on free s by the equations used here. A projection could use other parts of B in its identity test, even when their effect is hidden on Q a. This distinction is required for (39).

### Checks on the method bound

[method.py](../experiments/overnight-return-r2/method.py) checks both upper bounds on a concrete V with **free** r and free packet. At V=W³(I), with I the identity type, the node counts for V, G(V), the hidden construction and M(V) are respectively 19, 27, 37 and 43. Neither smaller projection fixes an arbitrary free method. The script also checks I≤G(V), in contrast to fact 4 for V→V.

**Change only the first map.** Let v₀ be a closed point. For the recursive argument take λ_:V.seed(h), with seed as in (20). If the first map is constant v₀, the following 15-node type suffices.

    S=∀Y.(∀Z.G(Z)→Y)→Y
    P m[Y] z = m[Y] (ΛZ.λf g b.z[Z] b) (z[O] 0_O)
    I s[Y] h y = s[Y] (ΛZ.λb.h[Z] (λ_:Z.v₀) (λ_:Z.seed(h)) b).

Here P I=id on free s. The composite I P fixes the changed method on every free packet. Switching back to id_V while leaving the same recursive argument breaks the equation. The constant also fails the generic conclusion in fact 3. Running `python3.12 -B experiments/overnight-return-r2/method.py` gave 12 comparisons and 99 cached contractions with the previous limits. These controls do not assume an open recursion solution at W³(I).

## Conditional counterexample to an arbitrary smaller projection

15 December 2026 · **draft ordinary proof, requiring review**. This section uses the exact hypotheses in the [two common returns construction](#two-earlier-returns-at-the-whole-carrier), not a solution of (5) from finite tests. It changes the programs and the carrier again.

**Proposed result.** If any finite closed solution of (5) exists, there are finite closed V,C,R satisfying the full open G law with the two actual common returns above and the following sharp restriction. Take **any** finite closed S and closed P:V→S, I:S→V satisfying

    P ∘ I = id_S            I(P(C (pack[X] j))) = C (pack[X] j)        (43)

on fresh X,j:X→V. Then either I ∘ P = id_V and |S|=|V|, or |S|≥|G(V)|=|V|+8. Both bounds are attained even for preservation on a free packet. In particular no strictly smaller S works.

The converse from such a full solution to (5) is necessity. Thus the proposed *universal* implication from these returns to a strict decrease by (43) would be equivalent to nonexistence in (5). This is a conditional reduction, with no actual one-map solution asserted. No minimum carrier assumption is made. The two returns mean the two matches on the same traversal and the two callback transfers in the theorem above. Their local callback inputs remain separate. We do not assume one argument depending on both answer variables.

The proof has two parts. First the obstruction to (43) works with an arbitrary fixed closed D and some parameters that need only have the stated types. Then the previous marked split supplies the parameters, full step and returns under (5). Use ordinary System F with both η rules, finite type expressions and type size as above. There are no tests of type equality in the programs.

### A type that carries the callback

For a type D use the following **raw** templates. K is as in (38).

    L(D,Z,Y) = ∀X.(X→D)→(X→Y)→(Z→X)→Y
    M(D,Z)   = ∀Y.K(D,Y)→L(D,Z,Y)→Y
    H(D,R)   = ∀Z.M(D,Z)→G(Z)→R
    U(D)     = ∀R.H(D,R)→R                   V(D) = W(U(D)).

Write U,V at the chosen D. Each occurrence of D in U(D) is positive. In M the two ways to D each cross two domains, and U adds two. Use the structural action U(j) on a map j, including the indicated precompositions. Identity and composition follow by the two η laws. Define

    put[Z] m b [R] h = h[Z] m b                at U.

Suppose e:V→D and r:∀Y.K(V,Y)→V→Y are closed. For β:Z→V put

    m(β)[Y] h l = l[V] e (r[Y] (pull(h,e))) β.                       (44)

The rest of the obstruction only needs a term m(β):M(D,Z) defined uniformly for generic Z,β with no other free parameters.

Let A be fresh. For any closed type T, form T⁺ by replacing every variable leaf B, including every bound occurrence, by (A→A)→B. Use fresh names. There are maps i⁺_T:T→T⁺ and l⁺_T:T⁺→T with l⁺_T ∘ i⁺_T=id_T. At a variable ignore the extra argument and read at id_A. At an arrow precompose by the reverse map on the input and postcompose by the forward map on the output. At a universal instantiate at a fresh variable and reabstract. These clauses prove the identity by structural induction. They do not translate any term of the research problem.

Use the ordinary Church pair C×D=∀R.(C→D→R)→R with its two projections. No η law for pairs is assumed. For k:U→A define

    B_A    = V⁺ × (U⁺→A)
    α_k v  = pair(i⁺_V v, k ∘ l⁺_U)
    β_A w  = l⁺_V (fst w).

Then β_A ∘ α_k=id_V. Crucially **no subtree of B_A is closed** at fresh A. A variable viewed alone is free, and every universal subtree contains A free, including the pair binder. Every arrow subtree has an open child. This assertion is about a subtree viewed on its own, with outer binders removed. In particular a subtree supplied by a type operand with no A can never be a closed part of B_A.

Define the actual constructor, for free a:G(V), by

    F(a,A,k)   = put[B_A] (m(β_A)) (G(α_k) a)
    C a [A] k  = k (F(a,A,k)).                                      (45)

For brevity from now on let t=(X,j) denote the two fresh inputs and write aₜ=pack[X] j and Fₜ(A,k)=F(aₜ,A,k). These outputs distinguish different j at fixed X. Open at A,k, then at a fresh R,h. The second field has short form pack[X] (α_k ∘ j). Apply G(β_A) to recover the packet. In particular no active encoding of these outputs can be independent of j.

### A size test for a transmitted packet

For this paragraph only, fix A at the polymorphic identity type and k at a closed constant. All types below are now closed. Define

    C₀     = ∀R.H(D,R)→G(B_A)
    E₀ a   = ΛR.λh:H(D,R).G(α_k) a      : C₀
    D₀ w   = G(β_A) (w[A] h₀)           : G(V)

with h₀ a constant handler returning the polymorphic identity. Then D₀ E₀=id.

**Size test.** Suppose J:S→C₀, L₀:C₀→S are closed maps, and Q₀[X] j:S is closed after abstraction. Assume J(Q₀[X] j)=E₀ aₜ. Either of the following suffices for |S|≥|G(V)|=|V|+8.

* L₀ J=id_S on a free variable.
* S=∀R.(Δ ⇒ R)→R as in (30), with just one branch. L₀ J is identity on the tag with **all** slots of Δ fresh. Q₀ always has tag form, with possibly complex slot expressions independent of the tag's own result and handler.

Here the first alternative does not assume any form of S. In the second alternative Δ can have dependent slots in arbitrary order. Identity on tags is weaker than identity on an arbitrary free S.

**Proof by marking.** Use the [separate copies calculation](#separate-copies-of-the-syntax) with a different q for every binder, and separate u,v names for the individual leaves. Use rule (8) even for **different** leaves of the same binder. After the calculation one can merge sides and interpret all its operations in ordinary open System F as below. We use the following details of the calculation.

* For a retraction on a fresh input, put the marked boundary between the encoder and decoder. Its result on that input is the structural action on the input type with one word of q's at each binder. At each variable leaf the associated word uses the operations at individual leaves, in the order forced by the binder word and variance. Indeed after β and (8) the erasure copies the variable. Every surviving type operand is a bare variable under the marks. Opening at fresh arguments down to a terminal, then comparing each input, gives exactly the [list proof](#reading-the-lists). This applies as well on a fresh **tag**. Open the result at a fresh R,h. Its head is h, each supplied bare type slot comes from the corresponding input slot, and each term slot copies the corresponding input variable. At a term slot the expected type has the supplied words at its earlier variables. The actual declaration has the original variables. The same argument on its η expansion gives those words at the leaves, as well as the words for its local binders. The external result binder R and the terminal occurrences of R can be given empty words. Thus in the tag case the result is the structural action applied to this tag. The calculation only used the given identity at the indicated inputs.
* Such actions compose by substituting words, also when some words are empty. Replace the q for a binder by the nested q's of its word and a leaf operation by its associated sequence. A cancellation at a source binder expands to successive cancellations in reverse order at the corresponding binders. Both endpoints use the same binder word, even if they use different leaf names. The substitution therefore preserves (8), both β rules and both η rules. At a surviving leaf the operations are either all u or all v. Thus substitution on those lists creates no cancellation. These statements also follow by induction on the structural action at arrows and universals. They apply to compound instances because the action stops at a written variable leaf.
* To read the final comparison, use a concrete interpretation. At each marked binder b take two independent fresh type variables P_b,Q_b. At each negative leaf e take its own pₑ:P_b, and at each positive leaf f its own w_f:Q_b, with signs relative to b's body. Use the following open terms and types.

      q_b(Z) = ∀R.(Z→P_b→R)→Q_b→R
      uₑ[Z] x = ΛR.λh:Z→P_b→R.λ_:Q_b.h x pₑ
      v_f[Z] z = z[Z] (λx:Z.λ_:P_b.x) w_f.

  Every v_f after any uₑ of b gives identity. The clauses commute with substitution for all earlier variables, with fresh names at each abstraction. Thus every equality used from the two calculations holds in **ordinary** open βη conversion. Opaqueness is only needed when obtaining the symbolic lists. We never infer a symbolic reduction by running an arbitrary program on the interpreted q's.

  At the final transfer one can read the ordered binder words on independent fresh type operands. Their outer symbols are distinguished by P_b,Q_b, and a nonempty word is compound. To read leaves, open the η comparison at each copied neutral. Terminal calls with a list of v's have neutral head and all the supplied w_f in order. A list of u's on a neutral exposes its pₑ in the free handler arguments after opening the introductions. Each next u wraps the preceding value, and there is no following v here. All these occurrences survive. To see this even under η, compare after applying each copied function to fresh inputs. The types at the two ends of each binder are fixed by the binder comparison. At a terminal, simultaneous comparison of the resulting neutral and its arguments gives the indicated list. A vacuous binder still has its type operand. This shows why a singleton output at one position cannot be provided by the same nonempty source word as a **different** singleton at another position.

First isolate one **unmarked** use. We have D₀ (J (Q₀[X] j)) [Y] s = s[X] j. The [single demand proof](#strict-descent-from-the-original-one-map-equation) applies verbatim at boundary S, irrespective of the separate result type V of j. It uses only that X and j are fresh, that their types agree at the selected head and that there is a closed choice for the other copies. Here take O and λo:O.o[V]. Hence there is an elimination list Ω with only Y,s free satisfying

    (Q₀[X] j) · Ω = s[X] j.

The [separate copies calculation](#separate-copies-of-the-syntax) likewise allows S and V to differ. It gives the lists on X and V in this equation, with **no leading binder of S used in any list**. In particular the final result variable of S is bound by such an unused binder. The type operand supplied by Ω to any leading binder has at most Y free. It cannot be the fresh X or one of the fresh operands in the returned map.

Mark in C₀ the copy of the **original** binders and terminal leaves of V in the first component V⁺ of B_A in the result G(B_A). Also mark the hidden binder and its one leaf in G(B_A), with names q and v for the transmitted type and its return operation. Give every other position empty words, including the added arrow inputs. Call this action H₀, and the corresponding single, distinct marks at every binder and leaf of V simply H_V. Put X′=q(X) and j′=λx:X′.H_V(j(v[X] x)). Then

    H₀ (E₀ aₜ) = E₀ (pack[X′] j′).                                (46)

The structural action commutes with i⁺, and the reverse square commutes with l⁺. At a leaf the new argument is unmarked. At an arrow use both squares, and at ∀ use the same marked operand under the two binders. Thus the marking acts on just the first component of the pair. At G the map input runs backwards through v and its value forwards through H_V. This proves (46) under the stated interpretation. The free term j is only applied, with no naturality assumption.

Evaluate

    (L₀ (H₀ (J (Q₀[X] j)))) · Ω                                  (47)

at fresh Y,s. By (46), the two identities in the test and substitution at the free X,j, the term before Ω is Q₀[X′] j′. In the second alternative this uses the identity on tags instantiated at the slots of Q₀[X′] j′. Thus the answer is s[X′] j′. In the other order calculate L₀ H₀ J first at the generic input or generic tag. By the first point above it gives the action at S with fixed words from C₀. Apply this identity at Q₀, which in the second case is a tag. Now use the independent marked-boundary calculation on Q₀ and Ω. The result is (9) at S with its words replaced by the just calculated words.

The resulting word at every binder of V and at X must be its own singleton mark. A concatenation equalling a singleton uses one nonempty source word. Two different such singletons cannot use the same position of S. The same holds for each **leaf**, using the leaf names and their uncancelled lists. Thus besides the leading binders and their leaves, S has at least b(V)+1 universal nodes and l(V)+1 variable leaves, where b and l count the indicated positions.

There must be at least **two** leaves bound by the leading result binder of S. Indeed S has a closed point Q₀[O] (λo:O.o[V]). Close Y at the polymorphic identity type and s at a constant returning its point in Ω. This gives closed operands for the leading slots. If the result binder had no occurrence in a term domain of that prefix, use these operands on the closed point up to and including all leading slots, changing only the result type operand to O. Ignore any tail in Ω. This gives a closed term at O, impossible. The occurrence in that domain and the final leaf are both outside the lists.

Hence b(S)≥b(V)+2 and l(S)≥l(V)+3. Since an arrow and universal type has 2l−1+b nodes, |S|≥|V|+8. This proves the size test.

### An open type cannot silently change the callback

Work again at fresh A,k. Let q:U→A be any term in the ambient context. Take fresh Z, f:V→Z and g:Z→V. All other free declarations are independent of Z. Suppose a term w:G(Z) gives

    w[B_A/Z, α_q/f, β_A/g] = pack[X] (α_k ∘ j).                     (48)

Then q=k. In this assertion X,j,A,k remain independent. In particular q may depend on them, but Z,f,g are fresh for q.

**Proof.** Use opaque introduction f and elimination g on one argument with the single cancellation g(f v)→v. This is sound for the indicated specialization. Equivalently η-expand the two variable heads at their arrow types and cancel those applications. Normalize with β and this cancellation. Termination follows by sending Z to V and f,g to identities. Each β step remains a step and cancellations also reduce under this interpretation. No completeness of the added rule for the specialization is assumed.

At these normal forms a head other than f,g stays neutral with the same head on specialization. A head g with its first argument must have a neutral there, since that argument is at the atom Z and a head f would have cancelled. Peeling any further such g heads in the argument leads to an ordinary neutral. Its specialization under g is a first projection followed by l⁺_V. When fully opened, this is still headed by the neutral, with the type operand V⁺ at the pair projection. To check the latter assertion, apply the defining l⁺ to a neutral and follow the leading arrows and universals. Each only adds eliminations to that neutral, precomposing at term slots. At the terminal leaf evaluation adds the default identity argument. The same reasoning works if eliminations were already pending. Thus a surviving g head cannot supply an ordinary head with just fresh bare type slots, since at least the compound V⁺ would be retained.

Open w at fresh R,h:∀X.(X→Z)→R. After specialization the head is h at X. Before specialization it must already be h. Its operand must already be X because Z is replaced by a compound. Open the supplied map at fresh x:X. The generic result has type Z. After specialization it must equal pair(i⁺_V (j x), k ∘ l⁺_U) by (48). An ordinary neutral, or g on a neutral as above, cannot become that pair. On opening the pair the fresh pair handler would have to be its head. That handler was unavailable in the old neutral. Thus the result at Z had to start at f. Its second component on specialization is q ∘ l⁺_U. Comparing with k ∘ l⁺_U and composing with i⁺_U gives q=k. In particular the proof does not assume that the generic program only ever supplies constructed values to g.

### Two separations at an observed tag

We give the shared calculation for the cases of (27)–(33). Let Y, z be fresh, with z a vector of handlers ending at Y. A selected handler zᵢ has a sequence Δ of inputs, possibly including fresh type slots W and term slots d. For this calculation allow the written term domains in Δ to mention Y. Its slots occur in the type of the proposed smaller S, or inside a closed field of S. Let O(t):Y be an observation of t:U with just Y,z free. Let

    O(Fₜ(A,k)) = zᵢ · θₜ.                                           (49)

The left side uses the input at (45), with the subscript t on F denoting X,j as before. Suppose θₜ depends on j at fixed X. Components may depend also on A,k,Y,z. To see the possible type slots in θₜ, put into O the generic term

    put[Z] (m(g)) (pack[X] j′)                 g:Z→V,  j′:X→Z

for fresh Z,X,g,j′. The head at Y must be an exterior z. A head j′ ends at Z and g would need an input of type Z. There is no such input since X,Z can both be closed at O, with j′ the identity, g elimination, Y the identity type and all z constant. In this specialization O as a *type* denotes ∀P.P, independently of the observation notation. Thus the generic ordinary head is zᵢ with type operands written using just Z,X,Y. At g=β_A, j′=α_k ∘ j, Z=B_A these give the type slots of θₜ, independently of k and j. The term operands are the corresponding specializations of the generic expressions.

Use either of two versions of a pair of fields at a type Z.

* The raw fields have types M(D,Z) and G(Z). Put Φ[Z] M B = O(put[Z] M B).
* The abstracted fields have types ∀R.H(D,R)→M(D,Z) and ∀R.H(D,R)→G(Z). Put Φ[Z] M B = O(ΛR.λh.h[Z] (M[R] h) (B[R] h)).

In the raw case read M₀=m(β_A), C₀=G(B_A), E₀=G(α_k). The same size test holds with the two unused binders omitted, using D₀=G(β_A). In the abstracted case M₀ is the constant abstraction over R,h of m(β_A), and C₀,E₀ are as in the test. Before closing A,k retain them as parameters.

Suppose that for a type ζ written over A,Y and W, and terms M₁,B₁ at the two fields of ζ, we have

    Φ[ζ] M₁(w,Δ) B₁(w,Δ) = zᵢ · Δ                               (50)
    ζ[θₜ] = B_A             M₁(wₜ,θₜ) = M₀     B₁(wₜ,θₜ) = E₀ aₜ.

The first line holds with fresh Δ and independent older term inputs w. Apart from w the fields may use A,k,Y,z. The second line uses the actual slots of (49) and some wₜ. No extra free X,j are allowed in the fields before specialization. When using abstracted fields their abstraction must type check with Δ held fixed. We use raw fields when term slot domains may mention Y.

Since ζ[θₜ]=B_A has no free Y, ζ cannot use Y. If any type slot W occurs in ζ, its specialized operand must occur as a subtree of B_A. By (49) this operand comes from a type expression over Z,X,Y. It cannot contain X or Y. A closed type cannot be such a subtree, and an expression using Z becomes at least as large as B_A. Therefore the **only** alternative to ζ=B_A literally is ζ=Wⱼ at a single slot whose generic operand in (49) is Z.

**First separation, at a transmitted Z.** Suppose ζ=Wⱼ as just described. In this case we use the further hypothesis

    O(Fₜ(A,q))=O(Fₜ(A,k))                                          (51)

for some q:U→A, with wₜ independent of the new generic Z. Use the generic slot terms in (49) with g:Z→V and j′=f ∘ j at fresh f:V→Z. In B₁ supply these slots and wₜ, opening at fresh R,h in the abstracted case. This gives a term of type G(Z), since the selected slot is literally Z. Set f=α_q, g=β_A and Z=B_A. The slots are now exactly θₜ by (51) and comparison at zᵢ. The last equation in (50) gives (48). Thus q=k is forced.

**Second separation, at fixed B_A.** Suppose ζ=B_A. Then both fields have types independent of W and Y. We will show the type of the proposed projection has size at least |G(V)|.

First separate **all** slot and older input copies in the two fields in Φ. Keep Y,z,A,k fixed. Since their types are independent of W, the two copies can have distinct fresh type slots too. More precisely only the parameters other than those being held fixed are copied. Each type or term slot of the answer before merging must be exactly the corresponding input of one side. A term slot mentioning a type slot must have the same side by typing. Hence the assigned slots form two disjoint subsequences Δₘ,Δᵦ with their own dependencies.

The slots from M on θₜ are independent of X,j. Take the actual inputs for the M copy, and the inputs at a fixed packet for the B copy. The first field is M₀, which is independent of X,j, and so is the second field. Comparing at zᵢ proves the assertion. The dependence on j in (49) therefore occurs in Δᵦ.

Fix the M copy at its actual fields M₀. The observation on the B copy now gives zᵢ with exactly the supplied Δᵦ slots in their places, regardless of the remaining inputs on that copy. This is true on **fresh** slots. In particular none of their written term domains mentions Y. To see this, rename Y,z and their dependent inputs on the B side alone, which has boundary C₀ independent of Y. The outside head zᵢ is forced by the result type. Each supplied Δᵦ variable must fit its domain on both sides, as in (30). Here z, if used in the B field, has its own independent copy. This change also shows that the inside Y,z can subsequently be closed without any restriction on the outside Y,z.

Next separate X,j in the older input wₜ of the B copy from X,j in its Δᵦ slots. Fix all Δₘ slots at the previously obtained constants. The B field before merging is already E₀ of one of the two packets. Indeed E₀ aₜ opens at fresh R,h and then gives pack[X] (α_k ∘ j). Its type operand selects one X and the single j is at that domain. The other type expressions and the maps in α_k are independent of X,j. At the opened handler and the opened pair the copy of j can only have that same X. One can also see this by comparing long normal forms. The lifted i⁺ calls its input on exactly the leading slots of V, so the occurrence of j survives. If the older copy were selected, applying Φ with fixed M₀ would make the Δᵦ slots independent of j. Thus the packet comes from the Δᵦ copy alone. Close the older inputs at the fixed packet. We have obtained an encoder on fresh Δᵦ giving E₀ aₜ at their actual values.

Close the inside Y,z at the identity type and constant handlers, using those same choices in the actual slots. Fix A,k now at the closed choices of the size test. Let Sᵦ be the one-branch type with slots Δᵦ. It is closed and no larger than the proposed S. It has a closed tag from the actual values at a closed packet. To encode Sᵦ in C₀, open it at C₀ with the encoder just constructed on the fresh slots. For the other direction use Φ with M₀ at Y=Sᵦ. Give zᵢ the handler returning the tag of its Δᵦ slots, ignoring the others, and any other z a constant returning the closed tag. This is well typed because Δᵦ is independent of Y and of the deleted slots. The composite is identity on all fresh tags. The tag of the actual values encodes to E₀ aₜ. The size test gives |S|≥|Sᵦ|≥|G(V)|.

### Exhausting the projections

Suppose (43) holds with |S|<|G(V)|. Suppose further that I ∘ P is not identity. In the identity case S and V have equal size by fact 2. Write Qₜ=P(C aₜ). It depends on j because I(Qₜ)=C aₜ. The derivation of (27)–(33) only needs the fixed outputs, their head k and a closed point. These are all available by (45) and by taking the packet at O. We now apply those forms.

**First form.** There are a closed P₀:U→S and a term B(s,A,k):U with

    P₀ (B(s,A,k))=s                 B(Qₜ,A,k)=Fₜ(A,k).

At fresh R,h the term B(s,A,k)[R] h has head h or s, since the result R is independent of A. If the head is h, its type operand is already B_A by the second identity. Abstract the two fields over R,h. At Qₜ they become M₀,E₀ aₜ by comparison at fresh h. In the identity test P₀(B(s,A,k))=s separate the two inputs s. The selected one must be in the second field since the first at Qₜ is independent of j. Hold the first at Q of the empty packet. Close A,k. We have maps S→C₀→S with composite identity on free s, taking Qₜ to E₀ aₜ. This contradicts the size test.

Suppose instead the head is s. Just as in (28), S has one leading universal, say Y, with handlers z ending at Y. We may take

    B(s,Y′,k′)[Y] h = s[Y] J(s,Y′,k′,Y,h)
    P₀ u [Y] z      = u[Y] H′                         H′:H(D,Y)
    J(s,A,k,Y,H′)   = z.

Here Y′,k′ stand for the independent A,k. H′ has only Y,z free and can be chosen uniformly in A,k. To check the last point, P₀ on opening must first use its formal input. All its other occurrences can be replaced by a fresh formal u′. In the identity test substituting B(s′,A,k) at u′ for a fresh s′ gives exactly s[Y] z by separation. Since this B always has head s′, any surviving demand of u′ would expose s′, even in a term argument. Thus there was no such demand. Close u′ at a fixed point of U. This keeps the identity for every s,A,k, and hence also the value Qₜ on Fₜ(A,k).

In Qₜ[Y] z the head must be a particular zᵢ. Substituting J into a head j could never give the required h. Take the observation O(u)=u[Y] H′ in (49). Its slots θₜ are those of Qₜ[Y] z, so they depend on j. Open Jᵢ at its fresh slots Δ. Its head must be h by the third equation, since this is the only substituted input. Write the result as h[ζ] M B′. Set h=H′ in these two raw fields. The third equation gives the first line of (50). At s=Qₜ the comparison B(Qₜ,A,k)[Y] h=Fₜ(A,k)[Y] h was at **fresh** h. It gives equality of the type and the two fields before setting h=H′. After doing so the J arguments are z. This is the second line of (50). The transmitted alternative is impossible here since Qₜ is independent of A. The remaining alternative contradicts the second separation.

**Second form.** Use (30)–(33). To avoid collisions write H₁:U→S for the H there. Thus

    I s[A] k = s[A] J(s,A,k)
    Jᵢ(s,A,k) · Δ = k Lᵢ(s,A,k,Δ)
    H₁ (Lᵢ(s,A,k,Δ)) = tagᵢ(Δ).

For the occupied branch we have Qₜ[A] z=zᵢ · Θₜ(A,z). Use O(u)=H₁ u[Y] z. By (33),

    H₁(Fₜ(A,k))=tagᵢ(θₜ)             Fₜ(A,k)=Lᵢ(Qₜ,A,k,θₜ).

Here θₜ=Θₜ(A,J(Qₜ,A,k)). As a function of the free inputs it must depend on j. Otherwise H₁(Fₜ(A,k)) would be independent of j at arbitrary A,k. Using (32) would then make Qₜ independent too. Put

    q = λu:U.H₁ u[A] J(Qₜ,A,k).

At these arguments, (32) gives Qₜ[A] J=H₁(Fₜ(A,q))[A] J. The left is k (Fₜ(A,k)). The right is k applied to Lᵢ at the slots for q. Cancel the free k and apply H₁. This proves (51).

**Exact callback recovery would force an isomorphism.** Suppose q=k. Then H₁ u[Y] z cannot start at u since that head would persist. It must start at zᵢ. By (31) this is the only branch, and Δ has no type slots since the type operands of this head cannot mention any fresh slot. The slots are closed term types D₁,…,Dₙ by (30). At least one is needed since θₜ depends on j. Write

    H₁ u[Y] z = z · N(u,Y,z)

with N a tuple of n terms. Compare at free z in (31). Thus N(Lᵢ(s,A,k,Δ),Y,z)=Δ for **all** s,A,k,Y,z. Fix the parameters X,j,A,k in q=k at a closed packet and the closed A,k of the size test. Let J₀,Q₀′ be the resulting J,Qₜ, and write N₀(u)=N(u,A,J₀), L₀′(Δ)=Lᵢ(Q₀′,A,k,Δ). Comparison at the **free** k in q=k before this specialization gives the other identity L₀′(N₀(u))=u. By the pairing of heads in fact 2 a tuple isomorphic to the single U must have n=1. Hence S=W(D₁). Since N₀(Lᵢ(s,A′,k′,d))=d at arbitrary s,A′,k′, applying L₀′ gives Lᵢ(s,A′,k′,d)=L₀′ d. Thus I=W(L₀′) is an isomorphism with inverse W(N₀). This forces I ∘ P=id_V, contrary to hypothesis. So q≠k.

Inspect Lᵢ(s,A,k,Δ)[R] h. If its head is h, use its two fields abstracted over R,h. This is legitimate since the term domains in Δ are independent of R by (30). The type operand cannot contain R, by comparison at the actual slots against B_A. The last two displays for H₁ and F give (50) with w=s and wₜ=Qₜ. The transmitted case would give q=k, and the fixed case violates the size bound.

A head k is impossible at R. A head s would hide every Δ slot from H₁ behind the free s. In detail, on opening H₁(Lᵢ) to the handler and every argument, any demanded Lᵢ would give a surviving s. With no demand no slot can be recovered, whereas θₜ depends on j.

**A head from a term slot.** The last possibility is that Lᵢ starts at one of the term inputs d of Δ. A head u in H₁ u[Y] z is then impossible by (31), so again there is only one branch and no type slots. Further, there can be only that one term slot. Opening any required argument of z, a demand of Lᵢ is necessary to give the corresponding input variable and would start at d. Thus S=W(B) with this single closed term domain B. Write H₁ u[Y] z=z (N(u,Y,z)). Write T(s,A,k,d)=Lᵢ(s,A,k,d).

Fix Y at the identity type and z at a closed constant in N, giving N₀:U→B. We have

    N₀ (T(s,A,k,d))=d,            T(Qₜ,A,k,dₜ)=Fₜ(A,k),
    dₜ=N₀(Fₜ(A,k))=N₀(Fₜ(A,q)).

The last equality follows from (51) at H₁ itself. Here dₜ varies with j by the same argument for θₜ. Now T has head d. The argument for the head s in the first form applies to N₀ and T, holding s,A,k as additional parameters. In particular B has one leading universal Y with handlers z ending at Y. N₀ u[Y] z may be taken as u[Y] H′ with H′ independent of these additional parameters, by the same replacement of the other occurrences. This keeps the two displayed values since both F terms are outputs of T. The head in dₜ[Y] z must be a handler since T yields the open h. Take O(u)=N₀ u[Y] z and use its occupied branch. Opening the corresponding handler argument of T on fresh slots gives h[ζ] M B′. Using the two raw fields at h=H′ gives (50) exactly as in the first form, with w now including s and d and the actual inputs Qₜ,dₜ. In this application the slots of dₜ may depend on A. But (51) holds for this observation too. In applying (48) keep wₜ fixed, independent of the *new* Z,f,g. Once more the transmitted case would imply q=k and the fixed case gives |B|≥|G(V)|. Both are impossible.

This completes the proposed obstruction for (45), without assuming a bound on hidden type instances or using a relation between two open terms at different types.

### Supplying the full step and the two matches

Assume (5). Use the [power and hidden-type argument](#start-at-the-hidden-type) to obtain an old one-map solution, with single-list observation and a negative t occurring both in χ and in its own wₜ. Denote its word counts by λ(k) for χ and D₁(k) for the vector of returned positions. For this section choose the new D by translating that old type. Write

    Opt(B)=∀R.(B→R)→R→R
    P(X)=Opt(X)        N(X)=Opt(W(X))        J(X)=Opt(U(X)).

Insert these three raw arguments after every old universal. This is a finite substitution. U(X) here is the fixed template of (44), with its parameter X, **not** a reference to D in its own definition. As in (19) write E,d for the resulting operations with

    d (E[X] c n m j)[Y] h = h[X] c n m j                            (52)

at free X,c:P(X),n:N(X),m:J(X),j:X→D and arbitrary Y and handler h. The notation D₁ on count vectors is unrelated to this D. Let u₀:U be the tag at Z=O with second field 0_O and first field ΛY.λh l.l[O] (λo.o[D]) (λo.o[Y]) id_O. Put v₀=i_U u₀. Use i=i_U and l=l_U below.

    e₀ u = E[D] none none (some u) id_D
    p₀ d′ = d d′[U] (ΛX.λc n m j.m[U] (U(j)) u₀)
    e₁ v = E[V] none (some (W(i) v)) none (e₀ ∘ l)
    p₁ d′ = d d′[V] (ΛX.λc n m j.n[V] (W(p₀ ∘ j)) v₀)
    e v  = E[V] (some v) none none e₁
    p d′ = d d′[V] (ΛX.λc n m j.c[V] (p₁ ∘ j) v₀).

By (52), p₀ e₀=id_U, p₁ e₁=W(p₀ ∘ e₀ ∘ l ∘ i)=id_V and p e=id_V. Now define the closed recursor **before** the constructor.

    R[Y] g w = w[Y] (λu:U.u[Y] (ΛZ.λm b.
        m[Y] (pull(g,p)) (ΛX.λf r′ t.g[X] (p ∘ f) r′ (G(t) b)))).

Use e and r=R in (44)–(45). At the actual step the method sees h=pull(g,p), and the map in its third position is β_A at the specialization of A,k made by R. Therefore for free Y,g,a,

    R[Y] g (C a)
       = g[V] (p ∘ e) (R[Y] (pull(g,p ∘ e))) (G(β_A) (G(α_k) a))
       = g[V] id (R[Y] g) a.                                        (53)

The intermediate A and k in this display stand for Y and the displayed continuation on U. No equation is imposed on g or on the free packet. Replacing e in the constructor alone by

    e′ v = E[B] (some (α v)) none none (e₁ ∘ β)

for α:V→B and β:B→V changes p ∘ e to β ∘ α in both places. Thus the replacement passes (53) exactly for a split on the whole V, by comparison at free g. The symbols α,β in this replacement are independent of the two pair operations in (45).

**Mark the public cut.** In V select the copy of D in X→D inside L(D,Z,Y) in M(D,Z). Its sign is positive. At the chosen t in that copy the occurrence b is the result binder of W(t) in N(t). This has the same sign and the same callback gate as in (21). There are two distinct t terminals, one in the stored value of P(t) and one at the input of that callback. The former is positive relative to the stored value, in the same direction as the old first-map output in M(t).

On D let Hₖ act at P(X) by the indicated powers of ψ_X:X→X on the stored input and at N(X) by powers of σ_X:W(X)→W(X). Leave J(X) alone. The [proof of (21)](#finding-the-two-activations-in-the-full-law) with these fields gives

    d (Hₖ (E[X] c n m j))[Y] h
      = h[X] (Opt(ψ_X^{λ(k)}) c) (Opt(σ_X^{λ(k)}) n) m (H_{D₁(k)} ∘ j).

In that proof the third field simply forwards its witness on a variable, uses none at a compound and forwards the same witness at q. In particular its presence at every translated binder does not add a marker. The same type substitution proof and type η step now use three arguments.

Insert Hₖ at just the indicated positive D, not the other occurrence inside K(D,Y). Denote the structural action at V by Aₖ. Then writing r=λ(k), h=λ(D₁(k)) and Q=U(H_{D₁³(k)}) gives

    p₀ ∘ H_{D₁²(k)} ∘ e₀ = Q
    J′ = p ∘ Hₖ ∘ e
       = p₁ ∘ H_{D₁(k)} ∘ e₁ ∘ ψ_V^r
       = W(Q ∘ l) ∘ σ_V^h ∘ W(i) ∘ ψ_V^r
    R[Y] g (Aₖ (C a)) = g[V] J′ (R[Y] g) a.                       (54)

Only the first map of l in (44) gets Hₖ. The step argument h of that method is untouched, so the recursive argument in (54) is unchanged. The change to the outer callback can affect the second component of a pair, which β_A ignores. The packet identity therefore holds also in this marked calculation.

At the derived one-map observation (54) gives s[X] (J′ ∘ j). This is one list at the carrier input by the displayed definition of R. Take k=eₜ. Each of r,h,D₁³(k)ₜ is positive. With the result marker at b and ψ identity, the leading argument now gets the mark at parent V. In Q the structural U action opens **both** D occurrences with H_{D₁³(k)}. Choose the local b at the same selected occurrence, with fresh Z at the old t. It gets the mark at parent Z. No mark is inserted by the pair or by its projections. Thus the same literal domain t→B gives the two singleton transfers and the two callback gates, with U→A crossing at V→A, and Z→B at Z→B. This is exactly the argument below (23).

For the common matches set σ to identity. Then J′ v=W(Q) (ψ[V]^r v). The first demanded ψ is at the new P terminal, on the whole value, with all outside tests on V still in the stack. With just the input probe σ_X=W(φ[X]) the head sequence through s,j and the leading callback is unchanged before the first φ. The delayed argument at its input comes through the other t terminal at V. These are the two tests in [the origin proof](#two-applications-of-the-fact), with the same formulas for J′ and with Q identity on erasure. The closed type of each match separates the inner input and its outside arguments. Hence the **same** first match carries every fresh exterior variable of V, and the other carries every one below the first callback, including the local b. No claim about a particular third common match is needed.

**Sharpness.** For the first alternative of (43) take both maps identity. For the second take S=G(V), I=C and P the necessity step of R. Then P ∘ I=id on an arbitrary free packet by (53), hence I ∘ P fixes every constructor output. It is a proper projection since its value on free w:V opens at head k, where w[A] k has head w. This gives equality in the bound |S|≥|V|+8.

Subject to the marked transfer and size arguments this supplies the proposed conditional example. A counterexample to the universal implication here still requires a solution of (5) to instantiate it. The construction by itself is not such a solution.

### Controls for the sharp bound

[obstruction.py](../experiments/overnight-return-r2/obstruction.py) uses explicit System F programs and the existing normalizer. Run `python3.12 -B experiments/overnight-return-r2/obstruction.py` under the single-thread and 18 CPU second limits above. It gave 69 comparisons and 5,046 cached contractions.

* Take D equal to the polymorphic identity type. Then |V|=65 and |B_A|=341. The test visits every subtree of B_A, checks the split and reads the actual callback. It checks (46) with the hidden type marked and either one leading change on V or two changes at every binder. Here each opaque type mark is interpreted by adding an argument of a fixed inhabited type. Missing the hidden change fails each time. These programs check concrete actions, leaving the independent opaque names and the lower bound to the proof.
* A second producer of Z would invalidate (48). In place of a single f take f,f′:V→Z and use the packet of f′ ∘ g ∘ f ∘ j. At f=α_q, g=β_A, f′=α_k this gives the desired packet for independent q,k. Using f for both fails. The generic observation used in (51) has only one producer after j′=f ∘ j.
* At the same closed D take e and p constant at closed points. With the literal R as r, both the free and the packed inputs give the first expansion of (53). The required identity, full step and necessity split all **fail**. In a separate control set D=V of the preceding example, let the payload refer to this V and let e,p be identities. The new outside carrier V(D) now has 187 nodes. Use a **free** family r on the original V in (44). Both open steps give g[V] id (r[Y] g) a, and the necessity decoder is a left inverse. The two carriers differ, and r is not the tested outer recursor. The ordinary projection through U fails for both controls.
* The diagonal map through U(D) also fails on the closed example. Yet a single change to (45) allows a strict decrease, as follows.

**Remove only the padding of the first component.** In (45) replace V⁺ by V and omit its i⁺ and l⁺. Keep the second component including its dependence on k. In the split case p ∘ e=id the following projection works for this modified family. In the closed constant example it works with r independent of its last input. Such an r can use the empty packet and the step at O. Let

    S₀ = ∀Y.(∀X.(X→D)→G(X)→Y)→Y
    P₀′ t[Y] z = t[Y] (λu.u[Y] (ΛB.λm b.
                     m[Y] default (ΛX.λf r′ t′.z[X] f (G(t′) b)))).

Here default is the step returning z[O] (λo.o[D]) 0_O. For I₀′ s[A] k, call s[A] with the following handler. Given X,f:X→D,b:G(X), use the hidden type X × (U⁺→A). Return k applied to the corresponding put. Its payload is G(λx:X.pair(x,k ∘ l⁺_U)) b, and its method is

    ΛY.λh l.l[X] f (r[Y] (pull(h,e)) ∘ p ∘ f) fst.

For constant r in the equal-carrier example the middle map can instead ignore its input and apply r[Y] (pull(h,e)) to a fixed closed point. Thus P₀′ ∘ I₀′ is identity on free s. On a modified output P₀′ returns the tag at V,e,a. Rebuilding at this tag gives the full modified output by p ∘ e=id or constancy. In particular both the tag and the return at the same X matter. The scripts checked sizes 22 against 65 and 83 against 187. On a free packet and on a fresh packed map the same decoder also recovers the very same tag from the **padded** output. Its section then fails to preserve that output. This is the reason the argument about the subtrees of B_A in (50) is needed.

[names.py](../experiments/overnight-return-r2/names.py) independently builds the ordinary open interpretation in the size test, at each **position** of the complete C₀. The run with `python3.12 -B experiments/overnight-return-r2/names.py` gave 23 comparisons and 880 cached contractions. All four cross cancellations on two inputs and two outputs at the same binder pass. Reversing a cancellation fails, and each pair of names stays distinguishable on a neutral. The full (46) and both sides of (47) pass, including a tag-only decoder that fails at a free packet. One test includes a vacuous binder under an arrow, giving 3 active binders and 5 leaves for a 9-node V. The 65-node V gives 13 active binders and 28 leaves. In each case the normalizer checks the actual presence of all the distinct free names. Restoring the unused result binder and two leaves gives exactly 17 and 73 nodes.

These controls test specific program comparisons. They do not supply (5), prove the universal size bound by testing or verify a solution at equal carriers.

### Checking the three stages of the return

[chain.py](../experiments/overnight-return-r2/chain.py) separates the open calculation with (52) assumed from a finite computation without that premise. Use `python3.12 -B experiments/overnight-return-r2/chain.py MODE` with each mode separately under the same 18 CPU second limit. The normalizer retains the existing 20,000 contraction limit.

* `symbolic` uses a fresh D, an abstract E,d and exactly the same R in the call and the recursive operand. At each of the three needed heads it type checks the actual instance of (52) and replaces that entire head explicitly, outside normalization. It compares each resulting term to the previous stage, with the previous identity supplied separately. Both the identity and the arbitrary replacement α,β give the expansion (53). The open replacement changes the required answer. This checks 9 comparisons, 474 cached contractions, conditional on (52).
* In the other modes use the following actual finite pair. Write S=∀Y.(∀X.N(X)→Y)→Y and

      D′ = ∀Y.Y→(∀X.P(X)→N(X)→J(X)→(X→W(Y))→Y)→W(Y).

  Take U₀=U(S), V₀=W(U₀), V′=V(D′). Their relevant sizes are |S|=19, |D′|=106, |V₀|=95, |V′|=269. Store three consecutive nodes at the **same** handler of D′. They carry the P, N and J entries of (52) in that order. At the end open the remaining S under the pending continuation and send its N entry to that same handler. Read by taking Y to be the Church tuple of S,U₀,V₀,V₀. Each handler invocation stores its N tag at the first coordinate. In the remaining coordinates it uses J, N and P respectively on the preceding coordinate of its child. Read the first coordinate under the final fresh result and handler of S, so this uses no η law at Church tuples or tags. The explicit terms give e:V₀→D′ and p:D′→V₀.
* `direct` checks p ∘ e=id on a free V₀, the free-packet step and recovery. The answer is g[V₀] id (r[Y] g) a, where r is free on V₀. The tested outside recursor acts on V′. These are 3 comparisons with 762 contractions. The step thus has **unequal** carriers.
* `value`, `input` and `operand` check (54) at this split, varying only the D′ in L, with the two independent probes or the result-type mark. The induced map at the bottom of the three stages is U of the mark at S. The probes give the entire value and, after the leading callback, the entire injected argument. Changing the recursive operand also, dropping the exterior contribution, or using U₀ as parent instead of V₀ fails the indicated comparison. Each mode gave 6 checks, with 983, 1,001 and 1,039 contractions respectively.
* `trace` seals V′ in the **unmarked** comparison and checks the actual fresh open map. There are three separate singleton visits to the very same inner b with three direct callback gates. One uses V₀, the two local ones use fresh choices in the two S occurrences. One and the same match at the P terminal carries all 18 exterior type operands of V₀. A second match at the N terminal on the path to U₀ carries all 17 below the first callback. This uses identity of individual matches across branches, not sameness of their stored types. The run gave 103 earlier projections and 1,638 cached contractions.

**Scope.** The descent at W(U), (43) for (45), and the finite split just checked keep separate quantifiers. A closed full solution would imply (5), so the preceding conditional construction applies no matter how it was obtained. The candidate [height obstruction on #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7738455245) would exclude the premise already by the earlier split of W(U) through U from (19). This note does not assume or verify that obstruction. A useful falsification test for this draft is a smaller projection for (45) even with D the identity type and constant e. That would attack the size test or a separation directly, without first having to solve (5).

## Two meanings of projection

15 December 2026 · follow-up to the [sharp bound checkpoint](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7738821402). Use finite closed types and closed maps throughout this section. Every equality on a variable is in the open System F context. Idempotent means E ∘ E=E, proper means E is not identity. Retain the notation S≤T for a split through T on a free S.

For a full G solution C,R at **any** T let D be the necessary decoder with D C=id at free a:G(T). A factorization through S fixing every output,

    P:T→S,     I:S→T,     I (P (C a)) = C a,                           (55)

exists **if and only if** G(T)≤S. The forward direction uses P C and D I. Conversely given e:G(T)→S and p:S→G(T) with p e=id, take P=e D and I=C p. Then I P=C D and P I=e p are both idempotent. The first is proper by the isomorphism size test, since |G(T)|>|T|. If |S|≤|T| then the second is also proper by the same test. This last assertion concerns the indicated choice of maps. It places no restriction on other possible choices of P,I.

**A positive answer for an idempotent.** For T=W(U), (25) gives (55) through U itself. In fact take

    P = l_U                         I = C δ.                           (56)

Since δ l_U C=id on G(T), both composites are idempotent. I P fixes every C a. Both composites are proper by the same size test applied to the two presentations of G(T). This needs no premise about the two returns. If one only wants a smaller one-map solution, the maps i_U and l_U are already a split independently of (56). More generally, if S≤T by maps i:S→T and l:T→S with l i=id, then G(S)≤G(T)≤S. Here i,l need not be the maps in (55).

There is a packet version at (5) alone. Requiring I P (c[X] j)=c[X] j is equivalent to the existence of c′:∀X.(X→T)→S and d′:S→G(T) with d′(c′[X] j)[Y] h=h[X] j. One direction takes c′=P c pointwise and d′=d I. For the other use P t=d t[S] c′ and I s=d′ s[T] c. With an independent split i,l as above, c′[X] (i ∘ f) and G(l) d′ solve (5) at S. No identity on an arbitrary free packet, or idempotence on all inputs, follows by this argument on packed inputs.

**The stronger question** asks for P I=id at a free S as well as preservation. In (43) even preservation only at packed inputs was enough to obtain the conditional obstruction. The example (20) allows a strict decrease, since its constructor ends in i. Thus the two returns by themselves do not explain the positive example. If any (5) exists, (45) with (52) would have the very same two-return properties and forbid *every* strict decrease by such a split.

## A fixed carrier with unbounded minimum size for proper splits

Here is an unconditional test for the distinction, without postulating a solution of (5). We keep **both** the constructor type and the public carrier fixed. The constructor, projection and programs can depend on an integer n. The input used in the successful return test is restricted. We spell out the actual open equations that fail. This is an ordinary proof draft.

**Change the input of (45).** Let T be any finite closed type and keep the public carrier W=V(D) of (45). Here W alone denotes a type, while W(B) with an argument still denotes ∀A.(B→A)→A. Set B_A=T⁺ × (U(D)⁺→A). In the pair and projections use T instead of V, with α_k:T→B_A and β_A:B_A→T. Allow any uniform closed method m(g):M(D,Z) in fresh Z,g:Z→T. Write

    J:G(T)→W
    J a[A] k = k (put[B_A] (m(β_A)) (G(α_k) a)).

If P:W→S, I:S→W have P I=id and I P fixes J (pack[X] j) at fresh X,j:X→T, then

    I P = id_W      or      |S| ≥ |G(T)| = |T|+8.                    (57)

For clarity, in the [size test](#a-size-test-for-a-transmitted-packet) use T everywhere V appeared. The hidden name and the names of T are the ones counted. In (48) the neutral first projection uses the compound T⁺, and in (49) g takes Z to T. The head and single-producer proofs use only closedness of T. The distinct j test still follows by postcomposing with β_A. The two separations therefore give the bound |G(T)|. In [the case analysis](#exhausting-the-projections) the type of the proposed section's result remains W. In particular recovering k exactly still gives an isomorphism with W. The proof never requires T=W. Use the packet at O for the fixed point used to close other inputs. This proves (57) with these independent types.

### Closed programs at all finite depths

Use D=D′ from [the three-stage check](#checking-the-three-stages-of-the-return), so |D|=106, U=U(D) has 264 nodes and W=V(D) has 269. The letter J in J(X) below is the third slot from (52). For n≥1 let

    S₁     = ∀Y.(∀X.N(X)→Y)→Y
    Sₙ₊₁   = ∀Y.(∀X.N(X)→(X→Sₙ)→Y)→Y
    Uₙ     = U(Sₙ)                  Tₙ = W(Uₙ).

Counting the X leaf, the arrow of X→Sₙ and the arrow that accepts that map gives |Sₙ₊₁|=19+3+|Sₙ|. Hence |Sₙ|=22n−3, |Tₙ|=44n+51. The sizes of Tₙ and W are different at every n.

We first give f:Sₙ→D and h:D→Sₙ with h f=id. Use the fold of D at Y, seed y:Y and handler a. Write i_Y for the ordinary injection into W(Y). The body of fᵢ x at these arguments, applied further at fresh R,k:Y→R, is

    x[R] (ΛX.λb.    k (a[X] none b none (λ_:X.i_Y y)))              if i=1
    x[R] (ΛX.λb j.  k (a[X] none b none
                                  (λv:X.fᵢ₋₁ (j v)[Y] y a)))         if i>1.

These are finite nested definitions. To read from D take Y to be the Church tuple of S₁,…,Sₙ. Write πᵢ for the projections. At w:W(Y) define

    readᵢ(w)[R] k = w[R] (λt:Y.(πᵢ t)[R] k).

Use the tuple of tags at X=O, b=none and j elimination from O where needed as seed. On a[X] c b m j with j:X→W(Y), the handler gives the tuple whose first entry is the S₁ tag at X,b and whose entry i>1 is the Sᵢ tag at X,b,λv:X.readᵢ₋₁(j v). Take f=fₙ and h t=readₙ(t[Y] seed handler). Directly,

    readᵢ(fᵢ x[Y] seed handler)[R] k = x[R] k.

At i=1 this just projects the first entry. At i>1 the function in the projected entry reduces pointwise to the original supplied j by the previous identity. Two η rules finish. This argument works also after appending further coordinates to the tuple with any fixed seed and handler for those coordinates. In particular it does not assume η for Church tuples, or that x is a tag.

Let τ=W(U(f)):Tₙ→W and ρ=W(U(h)):W→Tₙ. Then ρ τ=id and E=τ ρ is a proper idempotent, since identity would imply equal type sizes. To make the two common returns occur at the **public W** define

    node[X] c b m j [Y] y a = i_Y (a[X] c b m (λv:X.j v[Y] y a))
    e₀ u = node[Sₙ] none none (some u) f
    e₁ v = node[W] none (some (W(i_U) v)) none (e₀ ∘ U(h) ∘ l_U)
    e v  = node[W] (some v) none none e₁.                              (58)

Append three entries Uₙ,Tₙ,Tₙ to the tuple. Use the points of (52) at Sₙ as defaults. Write read₀′, read₁′, read₂′ for reading each extra entry at its type via its projection. In the handler supply the three extra entries by selecting the some branch, or the default for none, of

    m with U(λv:X.readₙ(j v))
    b with W(λv:X.read₀′(j v))
    c with λv:X.read₁′(j v).

Write p₀,p₁,p₂ for folding D at this tuple and applying read₀′, read₁′, read₂′ respectively. The preceding calculation gives p₀ e₀=id on Uₙ. The next entry gives p₁ e₁=W(U(h) ∘ l_U ∘ i_U)=ρ, and the last gives p₂ e=ρ. Consequently

    p = τ ∘ p₂ : D→W            p e=E             E p=p.              (59)

Use the displayed R of (53) with this p. It follows directly from E p=p that R[Y] (pull(g,E))=R[Y] g. Both uses of g in R precompose the supplied first map by p. The equality holds at arbitrary open g.

### What the two tests return

First take the literal (44)–(45) with e from (58), r=R, input T=W. Call this constructor C⁰. The **entire** failure in its open step is

    R[Y] g (C⁰ a) = g[W] E (R[Y] g) a.                                (60)

This follows from β_A α_k=id and (59). The recursive operand and payload are correct. The first map differs by (59) and comparison at free g. The usual decoder gives G(E) a and on pack[X] j gives pack[X] (E ∘ j). This works on j=τ ∘ j₀, and fails at free j. In particular (60) concerns this specific R. It gives no solution.

The common returns can be tested independently of that failed identity. At the selected occurrence of D in L, after expanding the method, the first map passes through e and p exactly as in (54). Test at input τ z with z:Tₙ fresh and observe with ρ. Since ρ τ=id, the comparison on this part is p₂ (e (τ z))=z. The first node returns the whole argument through P at W. The second uses W(i_U) at W, returning its input through N before the map U(h) ∘ l_U. Thus both earlier closed choices really are W, although only a restricted input is being recovered. The trace below checks the origin of each fresh argument at n=1. It does not test all fresh W arguments on this restricted input.

Now take T=Tₙ in (57), and use the method

    m(g₀)[Y] a l = l[W] e (R[Y] (pull(a,e))) (τ ∘ g₀)              g₀:Z→Tₙ.

Write Jₙ for the resulting J and Cₙ=Jₙ ∘ G(ρ):G(W)→W. These are finite closed terms. For fresh z:G(Tₙ), a:G(W), Y and g,

    R[Y] g (Jₙ z) = g[W] E (R[Y] g) (G(τ) z)
    R[Y] g (Cₙ a) = g[W] E (R[Y] g) (G(E) a).                         (61)

Here the third position in the method gives τ ∘ β_A. Thus the same calculation as for (60) changes the packet by G(τ), and the last equality follows by composition. Again this is **not** the full rule. In fact Cₙ(G(E) a)=Cₙ a while G(E) changes an arbitrary open a, so Cₙ cannot have any decoder on free packets. For the inequality take pack[X] j and compare E ∘ j with j. Equality would give E=id by taking j constant at a fresh value.

### Exact size of the smallest proper split

The fixed pair of types G(W),W admits closed Cₙ for which the minimum |S| in

    P I=id_S       I P ≠ id_W       I P (Cₙ a)=Cₙ a

is **exactly 44n+59**. The same holds for preservation only at packed inputs.

* For the lower bound use packed j=τ ∘ j₀. The output becomes Jₙ(pack[X] j₀) for arbitrary fresh X,j₀:X→Tₙ. Apply (57). This gives |S|≥|G(Tₙ)|=44n+59.
* For equality take I=Jₙ and P=R[G(Tₙ)] g₀ where g₀[X] j r b=G(ρ ∘ j) b. By (61), P I z=G(ρ E τ) z=z on free z. Thus I P fixes every Cₙ a. Its result opens at the callback where a free W opens at its variable, so this projection is proper.

On the other hand an output-preserving idempotent through the smaller 264-node U always exists for these Cₙ. Put δ=P ∘ i_U and use l_U, Jₙ δ. Indeed δ l_U Jₙ=id. In the first line of (61), evaluating at i_U (l_U (Jₙ z)) instead gives the same result. The only difference is the choice of A,k in α_k and β_A, whose composite is still identity in the required order. Both composites of the two maps are proper idempotents, by their heads at free inputs. The reverse composite on U therefore fails the extra identity of (43).

| n | Public W | Recovered Tₙ | Minimum proper split | Factorization (55) |
| --- | ---: | ---: | ---: | ---: |
| 1 | 269 | 95 | 103 | 264 |
| 6 | 269 | 315 | 323 | 264 |

Even the projection E through Tₙ does not preserve all Cₙ outputs. It is proper, splits through Tₙ, and |Tₙ| is eight below the proved minimum. Directly, it changes e in the first field to f h e, which supplies none in P where e supplies some. Thus exact recovery on the tested inputs has a different meaning from preservation of their constructor outputs.

### Checks of the actual fixed carrier

[image.py](../experiments/overnight-return-r2/image.py) uses the same explicit type checker and ordinary βη normalizer as above. No assumed instance of (5) or (52) enters the programs. Run `python3.12 -B experiments/overnight-return-r2/image.py MODE DEPTH` separately for the indicated entries with the same single-thread and 18 CPU second limits. Each cell gives comparisons and cached contractions.

| Mode | n=1 | n=6 |
| --- | ---: | ---: |
| split | 6 / 406 | 6 / 746 |
| step | 3 / 961 | not run |
| input | 5 / 1,028 | not run |
| trace | 18 and 17 uses / 1,113 | not run |
| weak | 5 / 573 | 5 / 1,443 |
| tight | 7 / 864 | 7 / 2,139 |

* The split test checks h f, ρ τ, both equations of (59), idempotence and nonidentity. The step and input tests check (60), its failure with identity, the free packet and the restriction to the image. The trace follows the selected D in p₂ (e (τ z))=z. It checks the two individual matches at W and their use for all 18 and 17 operands of that comparison, three singleton transfers and 103 earlier projections.
* The weak test uses generic e,p in the step after extraction. It then substitutes the actual programs into the surviving map ρ p e τ, checks the restored input of Jₙ and distinguishes both composite heads on free values. It also sees f h e differ from e. The tight test checks (61) at the concrete terms, the split on a free G(Tₙ), the unchanged input of Jₙ after projection, the failed open step and the identification of different inputs by G(ρ).
* One direct replay of all packet specializations and a version of the weak test hit the CPU limit. The final checks first reduce at independent open variables and only then specialize the displayed equalities. The initial size guess missed the X leaf in the extra input X→Sₙ. The explicit type counter rejected it and the formula above includes that leaf.

These tests are finite. The induction for the tuple, the separation proof and (57) are ordinary arguments. In particular the computations supply no search over all projections.

## A syntactic argument against the full premise

15 December 2026 · 17-RETURN-R2 · **ordinary proof draft for review**. This section supersedes the open conclusion above if it survives review. It uses the two orders on groups and the combinatorial target of [17-ARBITRARY at b5e7f4d](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md#two-orders-on-the-groups-of-a-type). The proof of both counting rules here uses [the remaining syntax of an argument](#retyping-one-surviving-argument) and labels on universals. It needs no semantic game, limit over finite observations, supply bound, or auxiliary equation of System F. I give all steps for this version, since the interface between the two rules matters.

**Effect on the question.** For W(U) the direct construction (56) already fixes every constructor output and factors through U. The other composite need only be idempotent. For a split with identity on the smaller type, (43)–(54) explain why a general positive answer with both returns would already exclude all solutions. I now propose that **the full open equation itself is impossible** for G on any finite carrier. This would leave no full example to which to apply a proper smaller split. The controls (60) and (61) violate that premise. They remain genuine counterexamples to inferences from partial recovery alone.

### Claim and dependence on the source rule

Write U ≤ V if there are explicit System F terms e:U→V and d:V→U with

    d (e p) =βη p                   at an independent p:U.           (62)

Use finite closed types. One may allow extra parameters in e,d, even o:O where O=∀B.B. Both kinds of β and η are allowed throughout. Separate the parameters of the two terms by taking fresh copies if needed. The copying fact used here is justified below.

The claim is a word inequality w(U) ≤ w(V) for (62). In particular for every finite closed S,

    W(S) ≰ S,                  G(S) ≰ S.                              (63)

Here W(S)=∀A.(S→A)→A and G(S)=∀A.(∀B.(B→S)→A)→A. In each body the parameter occurs below exactly two arrow domains. These are fixed positive bodies in [Mendler's formulation](../sources/mendler.md), with the ordinary [fragment and open equation](../research/problem.md). No general equivalence of translations is needed. For F=W or G put

    K(S,Y) = ∀X.(X→S)→(X→Y)→F(X)→Y
    C:F(S)→S,                  R:∀Y.K(S,Y)→S→Y
    R[Y] g (C p) =βη g[S] id (R[Y] g) p

for independent Y,g,p. Take d=R[F(S)] h where

    h[X] j r q [A] k = q[A] (λx:X.k (j x))                         for W
    h[X] j r q [A] k = q[A] (ΛB.λf:B→X.k[B] (λb:B.j (f b)))        for G.

The equation and both η rules give d(C p)=p. Thus (63) suffices. Free type parameters in a proposed solution may first be specialized, for instance to O. For the **one-map** version (5) there is also the following direct reduction. The two full-law obstructions do not depend on this translation. No corresponding conclusion for the individual reader ∀B.B→S follows.

### A short route from the one-map equation

Suppose c:∀X.(X→T)→T and d:T→G(T) satisfy

    d (c[X] j) [Y] s =βη s[X] j

at fresh independent X,Y,j:X→T,s:∀Z.(Z→T)→Y. This is the case relevant to the preservation question. The following simplification of (19) uses the permission to have an auxiliary o:O in (62). Neither the assumed maps nor the source law require that parameter.

Use the [extra-argument translation](global-one-map.md#carry-an-extra-argument-through-1) with raw argument W(X). Leave variables and arrows unchanged in structure and put

    (∀X.A)* = ∀X.W(X)→A*.

Give every free type name X a companion m_X:W(X). Translate ΛX by also binding m_X. Translate an application at B by applying first at B* and then to m_B when B is a variable, or to o[W(B*)] when B is compound. Leave the newly inserted types and terms raw. Translate ordinary annotations and commute with the other term operations.

This respects open raw conversion. Capture-avoiding type substitution commutes with the type translation by induction, since W is a fixed template. For terms, substitute B* and its indicated companion together. An operand equal to the substituted variable gets precisely the new companion. A compound operand stays compound and its default specializes to the new default. Induction under both kinds of fresh binder gives type β. Ordinary substitution is homomorphic, giving term β. Term η is preserved. At type η first contract the extra term η and then type η. Choosing o outside the original terms and freshening the companions throughout makes the calculation valid even with open intermediates.

Set U=T*. Write W(j) v [A] k = v[A] (λx.k (j x)). Define

    e v = c*[U] v id_U
    l t = d* t [W(U)] (o[W(W(U))]) (ΛZ.λw:W(Z).λj:Z→U.W(j) w).

The translated equation allows arbitrary companions at fresh X and Y. Now substitute X=U, m_X=v, j=id, Y=W(U), m_Y=o[W(W(U))] and the displayed handler for s. This gives l(e v)=W(id) v=v by both η rules, at an independent v:W(U). In particular the first companion is not forced to be the default when specializing the already translated open equation. This contradicts W(U) ≰ U directly. It explains why testing only a fixed type and a fixed first map before translation would miss the obstruction.

### Two orders and the word

Read a type down its result spine, listing every ∀ binder and arrow domain in order down to the terminal variable. Each domain is a child with its own spine. Use fresh bound names. On each spine group local binders by the equivalence relation generated by occurring free together in one child. Keep singleton groups even for vacuous binders. A child mentioning a local binder belongs to its unique group. The child need not mention all members.

* H ▷ J means the spine of J lies anywhere in a child belonging to H. This includes the root spine of that child.
* H → J means H is on a strict ancestor spine and a member of H is free in a child belonging to J. This implies H ▷ J, since the ancestor's variable is then free in the intervening child. Write l(H) for the maximum number of groups on a → path **starting** at H, counting H.
* w(V) is the maximum over chains H₁ ▷ … ▷ Hₙ in V of the reversed word l(Hₙ),…,l(H₁), including singleton and empty chains. Order lexicographically with a proper prefix smaller.

For W(S) the new A contains all old groups in this first order and has no outgoing directed edge. For G(S) the new A and B are nested above all old groups and both have height one. In particular in B→S the initial input B belongs to no local binder on that spine. The old children are unchanged since S is closed. Appending a 1 preserves order on these positive words, including the proper-prefix case. Thus

    w(W(S)) = w(S) ++ [1],         w(G(S)) = w(S) ++ [1,1].           (64)

Either exceeds w(S). Size, the maximum depth of a binder, and the number of visits to a binder are absent from this calculation.

### Following one branch of the identity

Here are details of the traversal needed for (62). First consider ordinary syntax. Compare the composite with p by opening its spine at fresh type and term variables, one for each binder and domain in order. Expose the head at the terminal atom. It must be p with exactly those type arguments and with term arguments convertible to the fresh inputs. Choose any one of the term arguments and compare it with the corresponding fresh input the same way. Call each such head calculation a pass. One obtains any branch of the finite type U. The prefix through a given head is independent of which argument will be examined next.

I use [normalization and the typed-endpoint comparison for raw conversion](../sources/child-transform.md#normal-forms). More explicitly, encode both applications by application and both binders by abstraction in the untyped calculus, dropping term annotations. Encode types by variables, a C D for arrows with codes C,D, and b (λX.c C a) for universals with body code C. Use distinct fresh free constants a,b,c. This respects the four conversions by substitution and freshness. The fixed final argument prevents η at a universal's own code binder. A neutral head at the end of a pass survives, and untyped βη confluence forces the stated head, arity and arguments. In particular a compound type code cannot be a fresh variable. At equal types this comparison recovers the indicated open identity, as follows.

Normalize typed β first. Its code is β-normal. At a neutral the declaration and successive explicit type operands fix the kinds and domains of eliminations. At a binder the expected type fixes the kind and annotation. So two such codes, when identical at one type and context, give the same β-normal term by induction. There is a related freshness fact. If a type name is absent from the code, the expected type and the declarations used by a β-normal term, it is absent from the term. At a binder use the fixed annotation and pass to the body after renaming. At a neutral read off each input type from the declaration and the preceding type operands, then apply the induction to its arguments. All free names of an explicit type operand are visible in its code.

In a coded η contraction the operand is exactly the bound variable. At a term binder the application must be a term application, since a type code cannot be a term variable. At a type binder the application must be a type application, since a term cannot code to a bare type variable. The preceding part is neutral by β-normality. In the type case its declaration predates the binder and its type is fixed by that declaration and its own explicit type operands, which do not mention this name. The freshness fact therefore excludes any hidden use in an annotation. In the term case annotations cannot hide a term variable. Type codes themselves have no η redex. Thus each coded η contraction shortens the typed term too, preserving β-normality since the replacement is neutral. This suffices for comparing the typed endpoints of raw conversions and for identifying the contributing free occurrence.

A consequence used twice below is that splitting occurrences of free term names and renaming free type names apart, when the new term is well typed and merges back to the old one, preserves a short answer that was a variable, up to the choice of its copy. Indeed merging free names creates no β redex and cannot create an η redex. Bound names stay fresh and merging cannot remove an occurrence of a bound name. So the new short answer is one copy. This applies to distinct free parameter copies of e,d, and later to separate occurrences in an argument. No comparison of closed observations is involved.

### Public openings with names

Separate e,p on side E from d on side D. The only initial link is a delayed gate around e p, converting V from E to D. At any stage a gate converts a **written** public domain L in V (possibly V itself) between the two sides, using an environment for its free enclosing public binders. Its argument is a whole expression on the source side. Its result is available to the destination side. For choice i in the environment, one side has the type Aᵢ it supplied, the other has a fresh opaque atom tᵢ, with assignment tᵢ:=Aᵢ. The assignment is for bookkeeping. The opaque side cannot analyze Aᵢ. The two instances of L use the indicated substitutions, avoiding capture. Only choices free in L are needed.

Use weak head evaluation, with no reductions under an unapplied binder or in a pending argument. When a gate is demanded, consume the entire written result spine of L. Its eliminations are available since the requested result is atomic. More explicitly perform the following operations on the pending applications at the destination.

1. For ∀, take the supplied type Aᵢ, allocate a new opaque atom tᵢ belonging to the source, and apply the source expression at tᵢ. Extend the environment. Allocate afresh on **every** demand, including demands of copies of the same gate. Aᵢ can use only already available names.
2. For an arrow, apply the source expression to the pending input wrapped in a new delayed gate at the written child, going in reverse, with the current environment. This gives a distinct birth for this child. Later copies retain its assignments.
3. At the terminal slot i use uᵢ:Aᵢ→tᵢ or vᵢ:tᵢ→Aᵢ as dictated by direction. These are typed operations across the two sides. Apply the remaining stack to this result. A waiting vᵢ first asks for the head at tᵢ, holding any remaining applications aside. Cancel vᵢ(uᵢ z) to z, then resume at Aᵢ. The opaque name fixes the index exactly. A u encountered with no matching pending v can only wrap a final result at a type erasing to an atom. Follow its input to the head as well.

For details, these rules maintain typing over the atoms as separate type variables, treating gates as fully applied constants from one instance to the other. The ∀ and arrow rules are ordinary application with the displayed substitutions. At the end of a written spine the two instances really are Aᵢ and tᵢ. A newly allocated atom cannot occur in the outside result. Canceling the indicated composite preserves the type exactly. A copied choice never changes its assignment, even when Aᵢ is itself a previously received name. The ordinary β rules leave the two sides separate. A substituted term enters the code of its own side. A delayed argument already enclosed by a gate has no dependency on a local binder awaiting substitution outside it.

Erase gates and u,v by dropping them and replace atoms recursively by their assignments. This gives ordinary typing and weak head reduction, with some steps of no change. The traversal terminates. Ordinary β contractions are actual contractions after erasure. Between them each gate opening consumes the written spine and leaves only its child domains as new gates. The sum of sizes of remaining gate domains strictly decreases at an opening, counting multiplicities in the expression and stack. Cancellation alone removes operations. The observation of a final bare result follows subexpressions. Ordinary open β normalization therefore suffices. Traversal of the finite exterior type needs only finitely many passes.

There is one important detail at a surviving neutral. All ordinary applications, even any held by pending v's, survive at that head after erasure. The head has to be the indicated exterior variable, with exactly its written eliminations and bare fresh type operands. Once those eliminations are made its terminal type erases to an exterior atom. A pending v with nonempty private stack would instead need a compound assignment there. Equivalently, at the neutral before resuming any stack, the unconsumed part of the written exterior spine, if nonempty, gives a literal arrow or ∀, never the opaque atom requested by v. Earlier exterior choices erase to atoms. Thus no private application remains. Unmatched operations around the head are harmless at this bare result. They are **outside** its arguments. In particular every surviving argument is an expression of ordinary regions joined by whole delayed term gates, with no pending terminal conversions inside it. Term gates arise only from supplying unevaluated arguments, never from passing a partial calculation on the head path.

At each pass the introduced exterior variables are on one side and the required neutral on the opposite side. This holds initially and the sides exchange at a child. At the opposite head every actual type argument erases to its fresh variable X. No compound can do this. The operand is therefore a chain

    X, tᵢ₁, …, tᵢₘ       with Aᵢ₁=X, Aᵢⱼ=tᵢⱼ₋₁ for j>1.              (65)

The list P_X=(i₁,…,iₘ) is in order of actual transfers. It has odd length because ordinary substitutions cannot move a bare name to the other side and each choice changes sides. All these choices occurred during this pass by freshness. At each later comparison of a child where X is free, one endpoint uses X, the other tᵢₘ, at **every** corresponding occurrence. This follows by substitution of the two operand lists when forming the types of the actual and expected arguments. Descent exchanges the roles of the endpoints. This argument also records the chain of a vacuous binder via its actual type operand.

### One cut and its letters

Stop after exposing a head. Fix one surviving term argument t that must give the fresh variable f. Call its exterior written domain Δ, using earlier exterior variables as parameters. The erased comparison is t =βη f. Separate every free term occurrence in the argument, including copies of f, in the ordinary erasure. There is one contributing copy by the copying fact. Cut at every occurrence of a remaining gate in the syntax of t. The resulting regions form a finite tree, rooted at the output of t, with gate occurrences as edges. A copied gate gives a separate edge. Each cut-off expression is closed over the local binders still enclosing its occurrence. Indeed a new gate was formed from a pending argument in the already open context. Subsequent substitutions are capture avoiding and do not reduce inside waiting gates. This is precisely the independence needed to retype the regions separately.

The **frontier** consists of all these gate occurrences. An unused copy around the whole e p counts too. Even a gate written inside the expression of another gate has its own edge. In a continuation, a public choice is below the gate whose demand generated it or whose demand generated the chain of new child gates leading to it. If a gate is copied preserve its pointer. If an already present inner gate is exposed keep its own pointer. New exterior variables contribute no gates. Thus every future public opening in this continuation lies below exactly one frontier occurrence in this sense.

Use one vertex for every past choice and one for every frontier gate. Join a gate to each choice free in its **written** domain with the environment at that occurrence. Do not search inside the actual supplied types for more links. A component gets one letter c. Write c(g) or c(i) for the letter of a gate or choice. Keep isolated vertices. For two variables introduced in a chosen suffix of passes we may instead retain just the choices of that suffix when forming the incidence graph. We will use that variant only for the first test below.

Multiply words by concatenating and canceling adjacent equal letters in pairs. Every letter is its own inverse. Reduction is unique since the only nontrivial overlap has three equal consecutive letters. Label the root region by 1, the empty word, and give the region across g from a region labeled q the label q c(g). Going back across it obeys the same rule. Write Q for the label of the region of the contributing f.

Here are the two syntactic statements. Orient lists from root toward the contributing region, that is, reverse a list when the variable was introduced on the side of f.

1. For **every** X free in Δ the word of P_X in these letters reduces to Q. The suffix variant holds for all such X introduced in the suffix.
2. For **every** binder Y written anywhere inside Δ, including at its root and including a vacuous one, continue to its pass. Label each transfer in P_Y by its generating frontier gate. This word also reduces to Q, using the full frontier graph.

In particular if X is free in Δ and Y is bound anywhere in it, the two reduced words agree. They need not be lists of the same length. No unique entrance into any written position of V is asserted.

### First test by ordinary substitution

Use a different fresh free type name Xᵠ for each word q and each exterior X introduced in the chosen suffix. For the full test take the entire prefix. The following simultaneous retyping at label q is called E_q. It commutes with arrows and ∀, leaving bound names alone after freshening. It sends such exterior X to Xᵠ and leaves earlier exterior variables unchanged. Define it at the old atoms by

    E_q(tᵢ) = E_{q c(i)}(Aᵢ)          if i is retained.                (66)

For earlier choices use plain erasure. Recursion goes strictly back in time. Earlier choices cannot mention a fresh variable from the suffix. Only finitely many labels are needed for a given finite calculation.

In each region apply E_q uniformly to the type variables of that region, including in annotations and type operands. Give every free term occurrence its own variable at the retyped declaration. This is ordinary System F substitution. The two types at a gate g now agree. They are the same written domain, and for each free slot i the opaque copy on one side expands by (66) at precisely the label of the supplying side since c(i)=c(g). For earlier choices both sides erase in the same way. This holds inside any nested binders. In particular a compound with repeated variables needs no choice among occurrences. One type substitution handles all of them. Independence from enclosing local binders lets us erase the gate and put the two typed expressions together.

Merging the fresh names gives back the original erasure. The new short answer is therefore the corresponding copy of f. Its declaration and the new root type must coincide position by position. Take any retained X free in Δ. If X is bare at the root then at f the last atom of (65) expands to

    X with index Q c(iₘ) … c(i₁).

This must be X with index 1. Thus Q is the reduced forward word. If X is bare at f, the root instead expands with index c(iₘ)…c(i₁), which must be Q. This is precisely the reversed orientation. This proof does not need a premise that every choice is incident to a surviving gate.

### Second test by retaining the opaque names

For this test keep **all** old choices. The idea is to make a separate copy of each old opaque name at each label, instead of expanding it immediately by (66). The copy has a unique assignment even across many gates. We can then continue the same calculation to the actual binder Y.

Here is the full auxiliary typing convention. It is used only to follow β steps, with no new equality on programs.

* A free type name has a label. Write ∀ᵠZ.B and ΛᵠZ.b for a binder introducing Z at q. Compare types with these labels retained, up to fresh renaming. Arrows and variables have the ordinary rules. A type application at ∀ᵠ requires, **only if the operand is a variable**, that its label be q. Every well-formed compound is allowed, including one with arbitrary internal labels. There is no rule matching an arrow's labels or equating occurrences of different names.
* Substitution for a type variable of label q accepts the same operands as that application rule. It preserves typing by induction. At an eliminated universal the bound label stays fixed. If the supplied operand was the substituted variable it either becomes a variable with the right label or becomes a compound. A compound operand stays compound. A different variable keeps its label. In annotations and result types substitute the whole type with all internal labels intact. This is capture avoiding through both binders, whose names are chosen fresh also for the inserted type and context. Ordinary term substitution preserves the labeled types and applications, by the usual induction. Hence both β rules preserve the convention. We do **not** ask for any lifting property of arbitrary βη conversions in this auxiliary syntax.
* Denote by L_q(A) a copy with every written universal at label q and every free type name a fresh copy at q. Use this also on the old opaque names, treated just as variables. Thus a whole ordinary derivation inside a region, including each type introduction, can start at one label q. As before split free term occurrences with the corresponding declarations. At a gate the two instances of its written domain have the two region labels, one per side, with the old slots given by those local copies.

For each old choice make this assignment at the receiving label q:

    tᵢᵠ := L_{q c(i)}(Aᵢ).                                          (67)

This is a private assignment between two sides, **not** ordinary substitution at label q. Old names remain distinct. To check (67) at a frontier gate, let the receiving region have label q. The supplying region has label q c(g)=q c(i). Its version of the supplied type is exactly the right hand side. If several gates refer to the same old choice and receiving label, their supplying labels are identical by this calculation. Thus (67) is single valued even with copying, with nested previously received names, or when Aᵢ contains many quantifiers. All assignments descend in creation time. This is the reason for connecting a gate to *all* its free old slots.

Continue the head calculation with these annotations. Give every frontier gate its ordered pair of region labels and keep the same pair, in the appropriate order, on the **written** part of every generated child. More precisely, an active gate has on each side the literal type with the universals of that side's label, substituting for the free slots the two instances from its environment. The substituted parts keep their actual labels.

* At an arrow this invariant gives precisely the type of the reversed child gate, with the labels exchanged.
* At ∀ the supplied operand A already satisfies its side's application rule. Introduce a fresh opaque atom on the opposite side with that side's label and assignment A, retaining A with all its current labels. Applying the source to that atom satisfies its own application rule. The two substitutions give the new instances of the written body. In particular the rule puts no uniformity condition on labels inside a compound received after the cut.
* At the terminal use the two types of this exact assignment as before. For an old choice this works by (67), since an old free slot at a descendant is also free in the generating gate. For a new one, its two endpoint labels and its actual supplied type were fixed at creation. Its occurrences stay with those instances on copying. At vᵢ(uᵢ z), typing at the intervening opaque atom forces the same copy including the label. Its assigned type on return therefore agrees **in full**, so all pending private eliminations type check. This includes returning a type with quantifiers carrying different labels or returning a previously received atom. No color change is made by this cancellation.

Keep the whole typed stack, including the intermediate type of each frame. Opening introduces only fresh keys and preserves all old frames. At cancellation the intervening atom fixes the key, so deleting the adjacent pair leaves both neighboring frame types unchanged. If Aᵢ contains an older tₖ, its copy in (67) is at q c(i). Its own assignment then uses q c(i)c(k). No equality c(i)=c(k) is required. This addresses the specific [independent stack check](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7740276863).

Forgetting labels and the copy distinctions takes every step back to the original one. Conversely we can follow every indicated head step. An ordinary β redex is still a redex. A gate has the required pending eliminations. At a cancellation equality of the two opaque copies is forced by the intermediate type, as just checked. No new term head or elimination has been introduced. At the first required neutral of t the occurrence is the contributing f, since erasing bookkeeping while keeping split term names has that short answer. Thereafter use corresponding fresh inputs for each child. This continuation uses actual head evaluation, never an η contraction with an unchecked label.

All the written universals of Δ at the root of t have label 1. At the declaration of the contributing f they all have label Q. Older exterior variables at both ends are bare or chains on bare atoms, so introduce no extra written universal. As we pass to children the two labels on their written parts exchange. Indeed each new actual exterior type operand at the required neutral erases to a fresh variable. It is again just a chain of atoms. Substituting it preserves the labels of every remaining written universal. The corresponding term variable was introduced with the other endpoint type.

Consequently at Y the starting label is 1 and the required opposite operand has label Q, or conversely. This applies even if Y is vacuous. The last operand is a variable, so the auxiliary application rule fixes its label. Along (65) for Y, each choice on a bare variable at a public opening starts at the current label by that same rule and gives a new atom at the other label of its generating gate g. Thus it multiplies on the right by c(g). Ordinary substitutions do not change a bare variable's label. A compound cannot become bare by any type substitution. The oriented word is exactly Q. This proves the second test, including repeated calls at the same written position with different actual choices.

This proof uses a coarser identification than the earlier [private records argument](#proof-by-labeling-universals). All old choices incident to a frontier gate count, whether they are used in a private return or not. In return (67) dispenses with records of movements through individual private types. It does not assert that the contributing term path alone suffices to locate all dependencies.

### From the tests to the contradiction

For each actual choice in (65) assign the successive weights +1,−1,+1,…,+1. Each list has total one. Reversing an odd list leaves each weight unchanged, and canceling two equal adjacent letters removes opposite weights. Thus either word equality gives equality of alternating sums separately for each letter.

Now use **all** public gate births on a prefix of the chosen branch, including gates that no longer occur. Keep a vertex for each choice, joining all choices free together in any such written gate, with its actual assignments. A gate with no such choices connects nothing. Call these the full components. For a segment starting later retain only choices made in it, ignoring earlier slots. Write n(C,X) for the alternating total in component C along P_X. The tests just proved give the following facts.

1. If X and X′ introduced in the segment are free in a common exterior child at a pass in it, then n(C,X)=n(C,X′) in every segment component through that pass or any extension. Each incidence of retained choices in the surviving argument already holds at the birth of its gate, which was in the segment if it uses one of these choices. Therefore identifying letters to the segment components preserves equality. Isolated gate letters make no contribution on the choice lists.
2. Stop just after the pass of X at a child Δ mentioning X. For any binder Y inside Δ and any component of that cut's frontier graph, the sum there for X equals the sum on P_Y below the frontier gates in it. This follows by comparing the two words at exactly the same argument. This graph uses the remaining **occurrences**, independent of whether other copies have been demanded. In particular the sum for an isolated unopened root gate must vanish, though it can generate several transfers.

For clarity about the passage to full components, form a forest of actual public openings. A demanded copy has a fresh opening. Its parent is the activation that **supplied** that gate, if any, rather than any expression in which the copy now sits. An opening creates all its choices and children in a single pass. Different children may be supplied before and after intervening binders on the same spine. A variable can be free in a child only after it is bound. The local groups are thus exactly the ones linked by the children when the activation is added.

Here are the forest facts used below. A full component has a unique shallowest activation. The participating choices there are in one group, called its root group. It reaches every group of that component by → paths, with equality allowed. Every gate mentioning one of the choices lies in a child belonging to that root group. On extending the prefix, two distinct old components cannot merge.

Indeed process openings in order. In an entered child all older choices used in it were already free in its written domain, hence already linked at birth. At a new opening any local group touching these choices in a child joins just that one component. Every old group touching this new group there has a direct arrow to it. A new gate with only old choices also gives no new link. New roots have no old choices. Induction gives the assertions, including the location of incident gates since the relevant child of the earlier root already contained this activation. The same proof works for a segment, deleting all older choices. In particular when the shallowest group is repeated across extended prefixes it is the very same activation. Any distinct activation reached down a path is at a strict descendant written position, even with repeated uses of one site elsewhere.

Take a source chain J₁ ▷ … ▷ Jₖ in U. Choose Xᵢ in Jᵢ witnessing the child containing Jᵢ₊₁, and any member at the end. Follow the source branch to the corresponding passes. At X₁ choose a full component with positive sum. Suppose C with positive sum is chosen at Xᵢ. At the child leading to Xᵢ₊₁, mark the frontier gates using choices of C. A marked gate sees no other full component. Sum the second fact over all frontier components meeting C, even those with no gates. The total of Xᵢ₊₁ below the marked gates is positive.

This last total is a sum of **whole component contributions** at the later pass. Every new choice linked to C must have come from a marked frontier occurrence. At the first link its generating domain had an old choice of C free. A new component still separate from the old ones has a single generating occurrence, since a choice created after the cut can occur only in literal descendants of that occurrence. An activation below a marked occurrence cannot join another old component because all its free old choices were already free in that occurrence. These arguments are unaffected by syntactic nesting of independent frontier occurrences. Thus one can choose a full component with positive sum there whose root group has either stayed the same or moved strictly inside a child belonging to the preceding one. Denote the selected root groups in V by Hᵢ.

It remains to bound their directed heights. Fix the positive component at Xᵢ and **separately** continue from its pass along a longest directed path Jᵢ→J′→… in U. This may use another member of Jᵢ or another child. The prefix up to the head and all its births stay fixed. The extended component still has the same positive sum on Xᵢ. Take the suffix starting at the pass of Jᵢ and ending at the last pass of this path. It contains all transfers of Xᵢ. One of its components inside the extended component therefore has positive sum on Xᵢ. In that same suffix component every member of every group on this path has this sum. Group links and directed edges have actual common-child witnesses, so the first fact applies. A witness at a pass can use any argument there before the continuation is chosen.

Shorten the suffix to start at the pass of J′. All transfers of its members are still present. The preceding component may split, but one of its parts still has positive sum on J′. Repeat. The root activation of each chosen suffix component lies in the first pass of its suffix since it is at or above a positive transfer there and no earlier activation is retained. Thus consecutive roots are strictly later and reached by nonempty directed paths within the preceding component. Hᵢ reaches the first such root, strictly if it already existed before the pass of Xᵢ. In particular

    Hᵢ = Hᵢ₊₁ or Hᵢ ▷ Hᵢ₊₁,
    l(Hᵢ) ≥ l(Jᵢ), strictly if i>1 and Hᵢ = Hᵢ₋₁.                    (68)

Projecting the activation paths to V preserves every strict directed descent. Collapse consecutive equal H's and compare words from the last index back. Before the first encountered repeated block comparisons are weakly favorable. At the last member of a repeated block the comparison is already strict, so losing another entry there cannot hurt. This proves w(U) ≤ w(V), also trivial for the empty chain. By (64) the proposed obstruction (63) follows.

The combinatorial deduction is the one in [b5e7f4d, lines 115–132](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md#L115-L132), applied here to births and occurrences separately. The critical claim for review is that the old-name assignment (67) lifts every continuation of the residual, especially across a compound return at a copied choice. It is independent of that draft's games. The [stack review](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7740276863) supports this specific step. It is not a review of the complete argument.

### Checking the size and depth controls against the word

[weights.py](../experiments/overnight-return-r2/weights.py) checks (64), the individual reader, vacuous and shadowed binders and the earlier controls. The dynamic computation maximizes among chains **ending** at each group. My initial version on descendants missed choices of shorter chains. The corrected version also compares every chain directly when there are at most twelve groups. It freshens binders at every written occurrence, including reused subtrees.

Run `python3.12 -B experiments/overnight-return-r2/weights.py`. There were 122 comparisons. For n=1,2,3,5,6 the word for the packet G(Tₙ) in (61) was (4,1,1,1,1), less than (6,4,1,1) for W, although its size eventually exceeds W. In the [fixed target control](#one-whole-carrier-choice-can-serve-arbitrarily-many-returns) the word for Gⁿ(I) has 2n+1 ones, always below (2) for the 26-node target. Its leading height remains one even as its depth increases. The reader on the 17-node U leaves (2) unchanged. These are finite consistency checks. They cannot verify the two tests at arbitrary terms.

### Two active copies of a private choice

Here is a control designed to break (67). It is a real split between different types. Use I=∀Z.Z→Z, U=W(I), J=I→I, and

    M(X) = J→(J→X)→X
    V    = ∀P.(I→P)→(P→I)→∀X.M(X)→(I→X)→X.

For a:I→P, b:P→I abbreviate b ∘ a by r. Define

    send(p,a,b,X,m,k) = m r (λh:J.p[X] (λz:I.k (r (h z))))
    e p [P] a b [X] m k = send(p,a,b,X,m,k)
    D_X = ∀Y.(X→X)→Y→Y
    a_X w [Y] l = w[Y]                    b_X v [Y] = v[Y] id_X
    d t [X] k = t[D_X] a_X b_X [X] (λj:J.λl:J→X.l j) k.

First, b_X ∘ a_X=id on an arbitrary open I. Thus d(e p)[X] k reduces to p[X] (λz.k (r (r z))) with this identity for r. This gives p at the original type. At the head p the **first** r supplied to m has crossed two separate closed J gates. The other r is used in the outside region. Both still need the same initial choice of P. Its assignment contains X twice.

Number the seven frontier occurrences in preorder at this cut. The term route uses just 1. Gates 2,3,6,7 refer to the same choice P and share a letter. The other three letters are separate. In the fresh Y calculation inside I, the transfers by generating gate are

    1 2 3 4 5 6 7 5 4.

This is in introduction order, so reverse if reading from the root. After the identifications the word reduces to the letter of 1 in either direction. There are actual matches at two different receiving labels for P, namely 1 (the empty word) and c(4)c(5). The second assignment must include the extra prefix. A closed variant replaces X→X by I and id_X by the polymorphic identity. Removing that prefix is rejected already by ordinary gate erasure in the open variant. In the closed one the ordinary erased types agree but the labeled terminal types fail. These are deliberate negative controls on the checker, with no change to the original split.

For the [more demanding private type](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7740276863), insert a field N(X) just before M(X) and use

    N(X) = ∀B.(I→B)→(B→I)→((I→B)→(B→I)→X)→X
    e p [P] a b [X] n m k =
      n[W(P)] (i_P ∘ a) (b ∘ l_P) (λa′ b′.send(p,a′,b′,X,m,k)).

Here i_P x [A] h=h x and l_P t=t[P] id_P. At this field d supplies ΛB.λf g l.l f g. The same identity follows by l_P i_P=id. The new B is assigned ∀R.(t_P→R)→R with an **older opaque** t_P. Their frontier letters differ. The check sees two distinct active receiving labels for each of the two choices at the first cut. The actual list is

    1 2 3 4 7 6 5 8 9 10 11 12 15 14 13 9 8.

It again reduces to the letter of 1. This tests the two independent assignments in (67) even when one is hidden inside the other.

For a separate test of **one written binder occurring twice on one list**, take M=∀Z.I→Z→Z, V=M→U and

    e p h [X] k = p[X] (λz:I.k ((λn:M.ΛY.n[Y] (ΛB.n[B] z)) h))
    d t = t (ΛZ.λs:I.s[Z]).

The single h at the cut is copied only on demand. At the inner type operand the gate list is 1 2 2 2 2. Both the leading ∀Z of M and the ∀ of its input I occur twice from that single gate. The result at p is the open identity. Counting one visit per written universal would discard required actual transfers.

### What was checked at the cuts

[frontier_words.py](../experiments/overnight-return-r2/frontier_words.py) uses the existing [System F checker](../experiments/positive_encoding/check.py) for ordinary terms. It checks the free composite independently, takes a cut at each argument of the exposed heads using [paths.py](../experiments/overnight-return-r2/paths.py), constructs (66) and ordinary-type-checks the resulting term. Then it keeps the names for (67) and runs a separate head evaluator, comparing labeled types at applications and cancellations. At each later pass it compares the generating frontier occurrences of **all type choices in order** and of each required chain with the original traversal. It checks both ordered equalities. The comparison is at the level of those lists, without demanding the same fresh identifiers. The two evaluators share substitution and ordinary weak head reduction.

Run `python3.12 -B experiments/overnight-return-r2/frontier_words.py MODE` separately for each mode. Limits per process are one CPU thread, 18 CPU seconds, 20,000 cached contractions, depth below 14 and 1,000 head iterations per pass. The counts include repeated continuations from different cuts. An interruption would be inconclusive.

| Mode | Open splits | Cuts | Passes replayed | Earlier occurrences | Later lists | Cross-gate old returns | With private tail | Cached contractions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| controls | 7 | 100 | 402 | 184 | 85 | 43 | 36 | 2,696 |
| fixed | 4 | 22 | 76 | 22 | 34 | 24 | 24 | 8,510 |
| challenge | 7 | 20 | 40 | 14 | 16 | 22 | 21 | 1,854 |

* The controls include the ordinary and translated reader, joint use at two activations, the identity and the earlier dependent splits. For the short one-map reduction the test takes c[X] j=pack[X] j with **different** result carrier G(T) and decoder identity, giving a real split of W(T*) through G(T)*. Translating after fixing the type at T instead yields the default o[W(T*)] and fails on a free input.
* The fixed runs use the earlier whole-target programs at Gⁿ(I) for n=0 through 3. Each time the target has 26 nodes. The extra layer height obstruction does not exclude these splits.
* The challenge runs use the four cases above, including the closed variant, and the three [copied argument, later root and two private tail controls of b5e7f4d](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md#L225-L283). The extra root contributes a canceling pair, not an empty list. The two intentional faults both fail as indicated. None of these splits supplies the full G law.

**Narrow Lean check.** [Exact stdin and results](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7740360647) for Lean 4.33.1, one thread. In an auxiliary de Bruijn presentation of labeled typing, `R2.preserve` and `R2.typeBeta` verify simultaneous type substitution under both binders and its type β instance, allowing arbitrary compounds and restricting bare variables by their labels. Both use `propext` and `Quot.sound`. The input uses total index environments. Its SHA-256 after reading it back is `94ce612e04b0b3b34a2e5786cdcf0217ce08351c218701d9e96b7c2b58f48b65`. This checks the additional typing condition. It gives no formal connection to the repository's raw syntax or proof that all actual traversals lift.

**Status.** The proposed syntactic obstruction is an ordinary argument for independent review. The finite tests check particular derivations. The next decisive review is to reconstruct the lift from an arbitrary βη identity through a cut with surrounding private applications and check that *all* incoming types at a surviving head have the two stated endpoints. A counterexample would have to respect the old assignments by label, both η rules and the split at a fresh variable.

## Stress test of the cut and height steps

15 December 2026 · 17-RETURN-R2 · ordinary proof draft. I rechecked [(62) through (68) at 6f0fc5e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/6f0fc5eee2becfe4145c8df9087e90dc227a7442/notes/overnight-return-r2.md#L1907-L2102). My conclusion is that (67) lifts every continuation **of the specified head traversal**, with the complete state retained. A claim of one common word for all descendants after an arbitrary stop would be false. The comparison at one surviving argument suffices. Below I give a second proof of that comparison which does not require typed lifting, and a shorter derivation of (68) for arbitrary finite closed types. I then extend it to open types.

### The exact η fact needed for a split occurrence

Here is a smaller alternative to general typed reflection. Use the guarded code in [the original comparison](#following-one-branch-of-the-identity). Raw conversion implies untyped conversion since both substitutions commute with the code, and freshness for either raw η rule implies freshness after encoding. At a surviving untyped variable head, confluence fixes that head, the number of applications and each operand up to untyped βη. This argument permits unreduced operands.

For the split occurrence there is one more point. Suppose n is a **typed β-normal** term whose code is convertible to a nonempty spine of bare names, with no assumption that the spine is well typed. Names retain their sort, term or type. Then its head is a term name, the indicated literal System F application has the type of n, and n converts to it. Induct on n.

* At a neutral, compare its code with the given spine. They have identical heads and arities. A type operand must already be the indicated type variable since a compound code is normal with a constructor head. For a term operand, recurse at the indicated single name. It must be a term name, with the required type. Congruence and the original typing of the applications give the conclusion.
* At λx:A open with x fresh for the target spine. Applying both codes to x gives the comparison for the body and the spine extended by x. By induction the recovered application ends in a term application at x. Typing inversion and removal of the unused x from the prefix give the required arrow type. Contract term η.
* At ΛX use the same argument with a fresh type name. The recovered application ends in [X]. The prefix uses only the old head and old operands. Hence its type can be computed in the older context. Instantiating that universal at X and abstracting X returns the same universal up to renaming. Type η is legitimate on this recovered prefix. No original hidden annotation is assumed fresh on the strength of its code alone.

For a typed comparison with a variable, normalize typed β first. The code is β-normal, and η shortening preserves β-normality. Splitting free occurrences and free type names, when well typed, cannot change a variable answer except for the copy. Indeed merging the names in the short code of the split term preserves normality. It cannot introduce an abstraction, turn a free variable into a bound one or remove an occurrence of a bound variable. The merged code is thus the original short answer by confluence. Apply the lemma at that single recovered name to see that its declaration agrees with the root type. This proves the precise use of η in (66). It also selects the same head when a probe is applied.

### Which computation is being lifted?

Start with (62) and the [typed endpoint comparison](#following-one-branch-of-the-identity). Use only ordinary head β steps, public openings, returns and fresh probes of surviving arguments. We do not decorate the intermediate terms of a raw βη derivation. The two η rules are used through the judgment at the endpoints.

Write the entire stack as applications. Represent a live gate as one node C_L(m), even for a remaining suffix L of a partly used spine. The two instances of L are given by its public environment. The nonordinary steps in the chosen head position are

    C_{D→L}(m) n       ↦ C_L(m (C_D^rev(n)))
    C_{∀Z.L}(m)[A]     ↦ C_L(m[tᵢ])             extend by Z ↦ (A,tᵢ)
    vᵢ(uᵢ z)           ↦ z.

A node at a terminal Z is already uᵢ or vᵢ applied to its input. The middle step takes a fresh i on every demand. The continuation of a started opening stays on the head path. Only the reversed argument is put aside. No step evaluates a pending argument or crosses an unapplied binder.

Here is why the head calculation can be used at **all** the required inputs. At the start of a pass the two types are literally the source domain with pairs of earlier bare operands substituted for its parameters. Initially they are U. Probe the full spine on the input side. In a gate opening the required output is bare, either the current test atom or the opaque atom requested by a pending return. A surviving unmatched introduction is followed only at an output erasing to a variable, so its input too is bare. A literal arrow or universal prefix must have the corresponding pending application before any such output. Erasure gives the ordinary head calculation. Between ordinary β steps the sum of remaining written gate sizes decreases on an opening step or a cancellation. Looking through final wrappers follows proper subterms.

The surviving neutral after erasure is the required variable with exactly the written applications. Any held applications would occur there too. Before those applications its type would have a literal arrow or universal prefix. A waiting v requires a literal atom instead. An introduction directly inside a v would have canceled, by exact equality of the intermediate atom. Unmatched introductions outside a neutral can only remain at a bare erased result. Thus all applications are at the neutral, inside any final wrappers. Its arguments contain no started opening. A partial opening remains on the head path until it finishes, and head β never turns that path into a pending argument.

In fact the arity argument works even with **arbitrary compound operands**. Let width count arrows and universals on a result spine. Substitution never shortens that spine, by induction on the type. Count frames from the neutral outwards, including held frames. If its literal declaration has width w and there are at most w ordinary applications in total, every ordinary application must precede the first conversion.

* Until the first conversion, a term application decreases width by one and a type application decreases it by at most one. A return v or an edge at a rigid free parameter requires width zero. Reaching either one therefore used at least w applications already.
* If the first conversion is an introduction u, its output is opaque. No application or rigid edge fits. A return at that atom would be the matching adjacent pair, already canceled by the evaluation order. Only further introductions can follow, and induction gives the same conclusion.

Here the total count is exactly the written source width by the erased comparison, and substitution in the declaration cannot lower that width. This deduction does not assume bare type operands. The hypotheses matter. Without cancellation vᵢ(uᵢ p)[Z] at Aᵢ=O has one ordinary application outside the pair. Without the width bound vᵢ(x)[Z] at x:tᵢ and Aᵢ=O is normal but has a held application. The latter x is not an instance of the required written O spine.

Each actual type operand erases to its corresponding fresh X, even for a vacuous binder. It is bare and following assignments back gives precisely (65). All those choices were made in this pass. No old assignment can contain the new X. A bare name changes sides only at a public choice, so the list is odd. Now take **any** term argument of that neutral. Its type and the declaration of the fresh variable to which it must compare are its written domain with the two preceding operand lists substituted. All old pairs swap sides and each new pair is the final atom of (65) versus X. This proves the stated literal endpoint invariant by induction. It does not infer the written shape of an input from the erasure of an arbitrary type.

### Redecoration at any reachable stop

Stop between any two steps above, or at the term about to receive a fresh probe. Include the whole expression, even a waiting v, an unmatched u and any partial spine. Each **occurrence** of a gate is an edge. Join it to the choices free in its remaining literal L as in the [frontier graph](#one-cut-and-its-letters). In particular a terminal node is incident to its one key. A gate nested inside its input has a separate edge. All choices already made are old. Give each component a letter. Every generated edge keeps the letter of the edge whose opening created it. Copying retains that letter. This rule never changes the letter of a pre-existing nested edge.

Label a region by the word from the root to it, reducing adjacent equal letters. Write q c for the result of crossing letter c at q. Split free term occurrences at the cut. Make a separate copy at q of each free type name in that region. Mark each ordinary binder there at q too. Treat visible opaque names as variables, stopping **before** expansion. Use exactly (67) for their assignments. This produces a typed decorated state. Indeed at any old slot i the two regions have words q and q c(i). Hence the supplying type is exactly the prescribed copy of Aᵢ. All occurrences demanding the same old copy prescribe the same entire type. Assignments of older opaque names inside it go back strictly in time. They can use different letters.

The stronger invariant is that each region still has the uniform decoration of its **visible syntax**, including the visible types on its side of each gate. Hidden expansions need not be uniform. A newly introduced free name has just one position word. A gate input is independent of all local binders enclosing the gate, also in its type. Initially the single public gate has this independence. Formation always uses a pending expression in the open context. Capture avoidance preserves independence under copying.

* In either ordinary β step the bound variable has no occurrence inside an intervening gate. Each replacement is therefore in the region of the redex, including under local binders. An inserted expression moves with all its own gates intact. For type β, uniform marking commutes with substitution at this word by induction on the type, renaming binders first. Earlier assignments are fixed over the open context and are never substituted into by a later β step.
* At an arrow the input n moves under two edges with the same letter. Its word stays q since (q c)c=q. The new gate reverses exactly the two types of the domain. The suffix keeps its ordered pair of words.
* At a universal the complete visible operand A is at q. Make the new name at q c with assignment that very operand. Apply the source to the name. Substitution gives the two instances of the remaining written body, including under its binders. A may contain arbitrary quantifiers, copies of old opaque names or the whole carrier.
* At a cancellation the two letters agree **before** checking decorated types. For an old i both edges descend from occurrences having i free in their written domain at the cut. This includes a terminal already present then. A child can use an old slot only if its parent has it free. For a new i both edges descend from its unique introducing opening. Occurrence inside another assignment cannot create a literal slot. Thus an adjacent vᵢ and uᵢ have the same letter c. The intermediate word is q c and the two outside words are both q. The key, including its word, is identical. By (67) or the fixed new assignment, the returned type agrees in full. Removing the pair preserves every visible position and every outer stack type.

The induction applies inside surrounding applications and waiting conversions since each replacement has its preceding result type. Replaying a step creates no extra ordinary head. Conversely each indicated step exists with the decoration. At a chosen surviving argument inherit the word of the exposed head and introduce fresh probes there. Keep the lifted names when following that argument. This proves the continuation assertion by induction, with no condition on how often a copy is demanded. Only finitely many copies of names are needed in each finite run.


### A direct check of the second word

There is a way to remove even the typed lifting claim from this part of the proof. Work in the uncolored traversal itself, with a letter on each gate edge. Count only the visible syntax of applications, abstractions and annotations. Do not count the implicit type of a gate as an operand in the term.

Mark one free occurrence by giving it a fresh name, or mark a new name at birth. All surviving copies stay at their original word. The substitution, double crossing and cancellation arguments above prove this without any decorated typing. At a universal record the supplied operand with its location **before** replacing it by a fresh name on the other side. No rule puts the stored assignment back in term syntax. A cancellation returns the term under the pair.

Suppose a fresh Y is introduced at word q. In (65) each later allocation reads the preceding name literally as an operand. Its position is already fixed, so the new name is at the previous word times the generating letter. The last name occurs in the actual type operand at the exposed head. All the ordinary applications there are in the head's region. Hence multiplying q by the successive letters gives exactly the head word. Vacuity makes no difference. This reasoning uses the actual chain and an arbitrary number of intervening steps. In particular no continuity assumption on a family of private assignments enters it.

Now return to the cut of [the two tests](#one-cut-and-its-letters), at a **single argument** t before its fresh applications. Split the free term occurrences. The ordinary short answer is the one contributing copy of f. This is also the exposed head after fresh applications, since erasure with the occurrences still distinct gives just that identity. The marked copy gives the location Q of this head. The inputs have word 1. For any next argument the new probe starts at Q and the required head is the corresponding fresh term variable introduced at 1. Its copies keep that word. Inductively the endpoints alternate, independent of the chosen child. Orienting the lists from 1 to Q gives the second word assertion at **every** written universal inside Δ.

The first assertion still follows by [(66)](#first-test-by-ordinary-substitution). I checked the suffix case separately. Old choices dropped before the suffix cannot contain suffix variables. At each edge, either its old slot is dropped on both sides or the retained incidence makes the two expanded types identical. The resulting ordinary term has a variable for its short answer, since merging the new free names cannot create a β or η redex. Its declaration agrees with the root type. At each retained parameter of Δ the unexpanded endpoints proved above are a bare name and the *same* last atom of (65) at all occurrences, in one of the two orders. Expanding from the last atom therefore gives the first word assertion. The contributing occurrence agrees in both tests because one can keep the split term names throughout and merge only the type names.

### Limits of arbitrary recutting

Two stronger readings fail on identities. Write O=∀Z.Z.

* At V=U=O the exposed expression can be vᵢ(p[tᵢ]), with tᵢ assigned X. Ignoring vᵢ as an edge while retaining its old assignment puts both the outer X and inner tᵢ at 1. Expansion at tᵢ would then give X at c(i), incompatible with X at 1. Keeping the edge puts tᵢ at c(i) and fixes this. The original child cuts have no such pending conversions in them.
* At V=U=O→O→O, with both maps the identity, start with fresh inputs f,g and X. Initially all transfers below the one public gate have the same generating letter. Recut after its two arrow steps. The residual, suppressing an identity redex at p, is

      C_O(p (C_O^rev(f)) (C_O^rev(g)))[X].

  The three gates have closed written domains. They are now separate frontier occurrences. The later binder probes in the first and second arguments give different one-letter words, one from each reversed gate. Both computations lift. The two inputs were supplied **before** this recut, so the single-argument alternation argument cannot identify their positions. This is why an arbitrary restart does not imply one global Q.

No claim concerns an arbitrary βη derivation, moving a cut under a still bound local variable used across it, or forgetting disjoint parts of the stack.

### Why the height comparison is uniform

Here is a proof of (68) using just one pass at a time. Use the finite tree of all exterior tests. Run once to each head and fork there, giving fresh activation identities to the different continuations. A pass is indexed by the path of **term arguments** from the source root. Its time is the length of that path. Each source group x has time t(x) at its spine. A target vertex is a local group at one actual opening, including its branch and activation identity. Its birth time is the time of that pass. Its height and written position are read in V. Even an interleaved sequence of arrows and universals on one spine belongs to one opening. Only a fresh demand of a supplied child or a copied gate starts another one.

Use all births for a prefix down to x, or keep only choices from time k through t(x), with k≤t(x). Join the retained choices free together in each **written** child at birth. Keep births even if later discarded. For a component use its earliest group r as root. Write

    N(x,k,r) = alternating sum on P_X in this component, X any member of x.

Absent roots have value zero. The total over roots is one. Equality within a group follows from common children as proved below. Orientation is immaterial for alternating sums because the lists are odd. Deleting adjacent equal letters removes opposite contributions.

**Root facts.** Process openings in order on one branch. The old retained choices at an entrance are all free in that supplied gate and were already linked at its birth. If it predates the segment it has no retained choice. A fresh outer gate has none either. A new local group's own choices are connected by its child births, with a singleton allowed. If a child of that group uses an old retained choice, its group has a directed edge to this local one. All such contacts are with just one old component. A child with only old choices joins nothing new.

Thus old roots never merge. Each newly attached group is reached by a nonempty directed path from its root, and all other local groups start new roots. Every gate using a choice of the component lies in a child belonging to the root. For a local choice at the root this holds by definition. Inherited choices already place the entering gate there. These statements use the actual supplying ancestor, even if a copy now occurs inside some unrelated expression. In particular an old root stays the same vertex on extension of the prefix.

**Common child.** For x→y and k≤t(x),

    N(x,k,r) = N(y,k,r)       for every r.

At the witnessing child on the spine of y, apply the first word assertion for the segment. Each retained incidence there was present at the corresponding gate birth. One may identify its letters with the segment components. A gate with no retained incidence contributes no choice. This gives equality for the two witnessing members. The same argument on a single spine gives equality along all links defining a group. Earlier sums persist to later passes since roots do not merge and no earlier list changes. This proves both the independence of representatives and the displayed equality, including zero on later roots.

**Restriction to one pass.** If r predates t(x), its contribution N(x,k,r) is a sum of whole contributions N(x,t(x),a) with l(a)<l(r). Indeed deleting older choices refines the retained partition. All transfers on P_X remain because X was fresh at this pass. Each new root a inside r was born in that pass, hence is reached from r by a nonempty directed path. If no piece remains the sum is empty. This proof does not require all the summands to be positive.

**Later containment.** For x ▷ y the full-prefix contribution N(x,0,r) is a sum of whole N(y,0,a) with either a=r or r ▷ a in written positions. At the child of x leading to y choose a witnessing member X of x. Mark each remaining gate by the earlier full root of its free slots, or leave it unmarked if it has none. A gate has at most one mark by the root facts. Apply the two word assertions at this very cut. Sum the equalities over **all** its frontier components meeting r, including isolated earlier choices. On the later side the sum counts exactly the transfers generated by gates marked r.

To see that this is a sum of whole contributions, propagate the identity of each frontier occurrence to the gates created by its openings. Nested pre-existing gates keep their own identities. All new choices with a common child either use the same generator or are joined through a pre-cut component. More precisely, any post-cut choice free as a slot in a later gate was allocated below that gate's generating occurrence. Any pre-cut slot there was already free in that occurrence. Hence every later incidence between new choices has one generator, and an incidence with an old choice respects the generator's mark. A component still separate from the old ones has just one generator. A component attached to an old one has its mark throughout, even when several generators contributed. A new root below a marked gate lies strictly inside a child of the marking root. No hidden use inside a private assignment affects this reasoning. This proves the sum claim, including signed cancellations.

**Height.** I claim l(r)≥l(x) whenever N(x,k,r)>0. Induct on l(x). Height one is immediate. Otherwise choose y with x→y and l(x)=1+l(y). The common-child equality gives N(y,k,r)>0. The vertex r was born by t(x), strictly before t(y). Restrict to the pass of y and take one positive piece a. By induction l(a)≥l(y), and the restriction gives l(r)>l(a). This proves the claim. If r already predates t(x), apply restriction once at x and use the proved claim on a positive piece there. This gives l(r)>l(x).

Start any nonempty source containment chain at a positive full-prefix root. For each next member use later containment to choose a positive root in the indicated sum. A repeated root predates the next pass and gives the strict inequality. A changed root descends strictly in the written containment order. These are exactly (68). The longest directed continuation in the height proof need not lie on the selected containment chain. Both uses share only the prefix up to the head. The empty chain requires nothing. On reversing the comparison, a repeated block gives a strict gain at its last member before any deleted entry matters. Thus w(U)≤w(V).

### Finite carriers with free parameters

One can even read (68) on finite **open** U,V, without first closing their free parameters. Keep such parameters Z fixed on both sides when separating the free term occurrences of e and d. Freshen all bound names apart. Groups and incidences count only the written bound slots. A free parameter is never a choice. There is one extra terminal case in the preceding proof.

When the literal terminal of L is a free Z, retain the edge C_Z(m) from Z to Z. Its erasure is m. Inspect m at that same bare type. The result Z cannot take an application or be the distinct opaque atom requested by a waiting v. The edge therefore stays outside the final neutral, possibly inside another final wrapper. It never cancels. An edge not yet demanded can still be copied or discarded. Thus the pass proof is unchanged, using Z at both corresponding endpoints. A chain for a fresh exterior binder cannot end at a fixed parameter.

In (66) leave Z unchanged. For (67) decorate the edge at word q with source Z at q c and target Z at q. No private assignment is needed for it. If Z occurs in a compound supplied at an ordinary choice, that whole operand is still marked on its one visible side. The terminal case only requires looking inside a gate, already covered by the position invariant. No child birth, new slot or incidence is added by a rigid terminal. Hence both word assertions and all component arguments apply unchanged. This also covers a type with no bound groups and the empty word. In (64) freshness of A and B for S suffices for the same increase.

### Returning to the open equation

For either positive body in (63), the displayed h in [the source calculation](#claim-and-dependence-on-the-source-rule) is a legal instance of the step at Y=F(S). In W the two domains on the path to S are the outer input and the input of S→A. In G they are the outer input and the input of (B→S)→A. The path inside B→S goes right. Neither argument needs strict positivity. With j=id the W callback reduces to k by term η. The G callback reduces successively by η at b, f and B to k. Both outer abstractions then contract by η. Thus the ordinary specialization gives (62) at a fresh open p, for every proposed pair C,R. Changing the carrier or adding term parameters cannot avoid this check.

For clarity, in (64) the new A is used only at terminal results inside its child. In G, B has an occurrence as the domain before the spine of S starts. It shares no child with a local group there. Closure of S excludes all further contacts. The new groups therefore have height one, and happen strictly above every old group for containment. Appending one or two ones preserves the lexicographic order of positive words even in a proper-prefix comparison. Each maximum strictly increases. A carrier with free type parameters in the source law can first be specialized to a closed type by substituting O for those parameters. This is a consequence for the specified [open, fragment-preserving interpretation](../research/problem.md) of [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf).

I also rechecked the optional [one-map reduction](#a-short-route-from-the-one-map-equation). The marked equation must still have independent X,Y,j,s when translated. At U=T* the input to the translated decoder has type U. Its output is ∀A.W(A)→(∀B.W(B)→(B→U)→A)→A. Substituting the two companion variables only **after** translation permits the first to be the arbitrary v. The resulting split through U may use o:O. This step is unnecessary for the direct full-law contradiction. The individual reader has no strict word increase.

### Checks for this stress test

[The small-step checker](../experiments/overnight-return-r2/audit_cuts.py) runs on the fixtures and ordinary [checker](../experiments/positive_encoding/check.py) of 6f0fc5e. It checks each typed identity on a free variable. Its uncolored evaluator takes one application at a time. At every pass it compares both unexpanded endpoint types to the written domain with the predicted operands. It computes component roots from old contacts and compares them with connectivity rebuilt from child births. It tests the signed equalities, restrictions, later decompositions and height bounds over every branch and every starting pass. The table counts containment comparisons under “Later”.

For the first nine modes a second traversal restarts (67) at every recorded state, even before a terminal pair cancels. This uses the labeling and type operations from [frontier_words.py](../experiments/overnight-return-r2/frontier_words.py). It compares the whole visible expression and both gate types up to renaming after forgetting labels, checks positions and types, and follows all later branches. “Lists” counts the later fresh lists checked from these restarts. “Private” counts cancellations with applications still waiting. Replays overlap. The last two modes run the endpoint and component checks only.

Separately, the first nine modes restart at the root or a surviving argument **before** probing. Ordinary expansion selects the contributing occurrence. The decorated computation must expose exactly that copy, with every new choice traced to the same generating occurrence as in the uncolored traversal. At the root the only generator is the initial gate. At 41 such cuts the comparisons passed for 159 choice origins, 27 earlier words and 45 later words over 865 states. The “Restarts” through “Private” columns exclude these extra runs. Cached contractions count both.

```sh
set -e
for mode in terminal opaque fork repeat initial tails copied nested parameters growth size
do
    (ulimit -t 18 && python3.12 -B experiments/overnight-return-r2/audit_cuts.py "$mode")
done
```

| Mode | Splits | Endpoints | Segments | Later | Restarts | States | Lists | Private | Cached βη |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| terminal | 2 | 8 | 6 | 0 | 14 | 61 | 12 | 0 | 8 |
| opaque | 1 | 2 | 1 | 0 | 18 | 171 | 0 | 0 | 16 |
| fork | 1 | 24 | 36 | 5 | 72 | 1953 | 117 | 0 | 14 |
| repeat | 1 | 8 | 10 | 1 | 33 | 561 | 12 | 0 | 37 |
| initial | 1 | 10 | 15 | 3 | 55 | 1540 | 81 | 20 | 75 |
| tails | 1 | 6 | 6 | 1 | 74 | 2775 | 37 | 184 | 78 |
| copied | 1 | 6 | 6 | 1 | 36 | 666 | 26 | 51 | 43 |
| nested | 1 | 8 | 10 | 1 | 119 | 7140 | 42 | 480 | 127 |
| parameters | 2 | 10 | 11 | 1 | 30 | 384 | 21 | 16 | 28 |
| growth | 6 | 150 | 320 | 64 | – | – | – | – | 296 |
| size | 1 | 106 | 472 | 156 | – | – | – | – | 152 |

Python 3.12.5, one thread, fixed inputs, depth below 20, fewer than 1,000 head transitions per pass, ordinary checker limit 20,000 cached contractions. A limit is inconclusive. All eleven modes passed on 18 open splits with 338 endpoint checks. The 451 restarts included 320 with a started terminal and 119 with an unfinished nonterminal spine. They covered 15,251 states and 751 private cancellations. The 893 segment checks included 43 negative component entries. These counts cover finite cases only.

* `terminal` rejects the missing terminal edge at stops 2 and 3 and distinguishes the sibling words after the recut.
* `opaque` takes V=∀a.I→a, `e p = Λa.λh:I.h[a] (h[a] (p[a]))` and d t=ΛX.t[X] (Λb.λz:b.z). The open composite is the identity on O. Both demands at the same written b receive exactly tᵢ for the outer a. The three choices have three separate roots. Adding edges through the hidden operand would require a directed path from the group of a to that of b, which does not exist.
* `fork` has U=∀x.(∀y.(x→y)→(∀z.(y→z)→z)→y)→∀b.(x→b)→(∀v.I→b)→x. Write U=∀x.D(x), R=∀x.U→D(x), V=∀x.R→D(x). Send p to Λx.λk:R.k[x] p and read t at x with Λz.λp:U.p[z]. The outer x,b form one group. The longest directed path uses y,z while the alternative containment enters the vacuous v. Both words are (3). The check encountered both repeated and changed roots.
* `parameters` includes the identity at free Z and a split for U=∀X.(∀Y.(X→Y)→Z)→Z through ∀B.(Z→B)→(B→Z)→U. Read at B=W(Z) with the usual injection and evaluation at the identity. The sender applies the two maps to the outer result of p. This exercises a free terminal and a compound private assignment containing that parameter.
* `nested` uses the two active copies with a nested private choice. `growth` includes the fixed target, compound return and two readers. `size` uses the lower split at n=6 from [image.py](../experiments/overnight-return-r2/image.py), reversing the size comparison, 129 through 106. No bound on the sizes of instantiations is used in the proof.

**Lean scope.** Lean 4.33.1, `lean -j 1 --stdin`. Exact inputs are on the issue. The position, chain and integer checks reported only `propext` and `Quot.sound`. The two [position](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741762017) and [chain](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742042892) blocks concatenate with SHA-256 `cb04452c6be2cf5e5a62b7e80a331238ccf8c1af8f7f3a0cb87ba6e7c6afb5ca`. In an auxiliary syntax `R2Cut.preserve` checks the local scope and marked-position invariant, and `R2Cut.finalWord` gives the word at a chain's actual last occurrence. The sorts use disjoint names and a single stack of local indices. The step rules assume the same letter at a canceled pair. Freshness and the recorded bare chain are hypotheses. [The integer deduction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741292597), SHA-256 `538e36270090345c39f5175ad93157b40ffb62b0103c56d1a9b5cd80b8e6c8ff`, proves `R2Check.bound68` from the stated root properties.

[The arity check](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742328413) uses the repository's actual type substitution. `R2Spine.noHeld` checks the frame argument above assuming normal typed frame shapes and the width bound, with `propext` alone. Its combined input has SHA-256 `87848ffc4456741c8143aa72d881072edf6a7ac2fd7fd9e4a21741ba1564a739`.

The separate [η check](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742525252) uses the repository's typing and conversion judgments. `R2Neutral.sameDeclaration` derives equality of the declaration and the type of the term, and raw conversion, from structural comparison data `Read`. Those data are the binder openings and matching neutral arguments in the ordinary induction above. Its combined input has SHA-256 `06243019fc56883c64eb8e2f88f519952f0e4282c0861231952ceaa636decad5` and uses `propext`, `Classical.choice` and `Quot.sound`. None formalizes the connection from raw System F to all those hypotheses.

**Status.** The full claim remains an ordinary draft for independent review. I found no failure of (67) in the specified traversal or of (68) for finite carriers. An independent reconstruction should check the bridge from raw βη conversion to ordinary head arity and the contributing split occurrence. The frame lemma checks what happens given that arity. A failure of the bridge would affect both word tests. The [next section](#from-raw-open-conversion-to-the-contributing-occurrence) gives a direct proof and the checked inputs.

## From raw open conversion to the contributing occurrence

15 December 2026 · 17-RETURN-R2 · ordinary proof with a scoped Lean stdin check. This discharges the ordinary head and occurrence question at the end of the [cut audit](#stress-test-of-the-cut-and-height-steps). It replaces the use of guarded confluence and normalization for this step. The global obstruction remains a draft.

### Statement and boundary

Use [F17.Has and F17.Conv](../formal/FrontierResearch/SystemF.lean#L96-L126). The free term and type indices are independent. System F term equality below is raw βη, including both η rules. There is no typing requirement on intermediates in a conversion.

Suppose Γ ⊢ m : T with n free type slots and m = f for a free term variable f. Pick j at least n and the length of Γ. Starting at j, allocate a new index at **each** successive → or ∀ along the result spine of T. Apply m to a fresh term variable at each arrow and to a literal fresh type variable at each universal. Substitute the latter in the remaining written type. Stop at the result variable. Use weak head β on this entire application, with no reductions in the pending arguments.

**Head.** The run terminates at f with exactly one argument for each such step, in order, with every type operand the literal fresh variable, even at a vacuous binder. Each actual term argument on this **one** final stack converts to its corresponding fresh term variable. It has that variable's declared type. Repeat the statement at each such argument. All children share the parent's run.

**Occurrence.** The following stronger reflection is useful for [(66)](#first-test-by-ordinary-substitution). Let x be a term *before* merging names. For any free type substitution τ, including impredicative compounds, and any map σ taking free term names to free term names, write x[τ,σ] for capture-avoiding simultaneous substitution.

    Γ ⊢ x : T     x[τ,σ] = f
    ⇒  ∃! i with x = i.  Moreover i occurs free, σ(i) = f and Γ(i) = T.    (69)

The equalities x = i and x[τ,σ] = f use raw conversion. Γ(i) = T is syntactic type equality up to binder names. No injectivity or type agreement inside a fiber of σ is assumed. There is no extra typing premise on x[τ,σ]. In particular the identity merge proves Γ(f) = T in the head claim. Number the free occurrences separately before merging to get a unique contributing **leaf**, even when m repeats f or reduction copies a subterm.

**Replay.** Let x = i be the marked answer and group its free names by any map ρ. Consider a second closure. Expand its saved environment by simultaneous substitution to get y. If the ordinary term erasure of y agrees up to pure βη with that of x[id,ρ], any head run ending at a reference returns ρ(i). This includes the reference of a completed FirstPass.Exec through public gates. It requires this starting correspondence and a run to a reference. The term-erased argument alone does not identify type operands.

### Observing a neutral without assuming normalization

Use the [finite observation model](../formal/FrontierResearch/Model.lean) and [two-environment interpretation](../formal/FrontierResearch/Tags/Meaning.lean). A value is a predicate on finite tokens, closed under weakening of observations. For a finite list D write H(D) for the observations entailed by D. Application tests a finite input and abstraction evaluates at the finite input of the token.

    ap(F,x)(a)   iff  ∃ D, F(arr(D,a)) and every member of D is in x
    abs(g)(a)    iff  g(H(dom a))(cod a)

Both sorts of binder use abs and both applications use ap. Ignore term annotations. A type variable has its environment value and a compound type has the empty value. The only syntactic property needed here is that substituting inside a compound leaves it compound. The two β cases use the two substitution identities and finite dependence. Both η cases use weakening of the corresponding environment and abs(x ↦ ap(F,x)) = F for closed values. This is [soundness for raw conversion](../formal/FrontierResearch/Tags/Conversion.lean), including ill-typed detours.

Extend the tokens with key(h,k) and see(i,a). Give both empty domain. Their codomains are key(h,k+1) and see(i+1,a). The finite dependence, closure and raw soundness proofs still go through unchanged. For any name h and list L of values, newest first, define

    N(h,L)(ground)    = false
    N(h,L)(key(g,k))  iff  g=h and k=length L
    N(h,L)(see(i,a))  iff  a belongs to slot i of L (false out of range)
    N(h,L)(arr(D,a))  iff  N(h,H(D)::L)(a).

Then N(h,L) = abs(x ↦ N(h,x::L)). In the see case the index increment skips the newly prefixed value. After finitely many arr tokens a membership test needs at most one observation of the new value. This proves finite dependence and monotonicity in that argument. Closure follows by induction on entailment. In the arrow case domain coverage includes the old finite hull in the new one. Use monotonicity there and the induction hypothesis on codomains. Thus for any closed value x,

    ap(N(h,L),x) = N(h,x::L).
    N(h,L) = N(g,M)  ⇒  h=g and L=M.                                 (70)

The first equality uses evaluation at a closed argument. For the second test key(h,length L), then every see(i,a). No N is empty. So already for two neutral spines raw equality forces the same head and total arity by assigning distinct N values to free heads. The two kinds of application use the same operation. Typing and fresh probes recover their sorts in the comparison here.

A nonempty observation really forces a finite head computation. For a token a define the stacks it accepts. Every token accepts the empty stack. An arr(D,b) accepts a nonempty stack if its first argument realizes every token of D and its tail is accepted by b. The other tokens accept every stack. Type operands realize every token. A term closure realizes a when its machine stops on every stack accepted by a. This definition descends on the finite token, since the requested tokens and b are strictly smaller than arr(D,b). Equivalently test dom and cod at any nonempty stack, including for key and see. Entailment preserves realization by induction, with domain coverage reversing the input requirement.

If the saved term environment realizes its assigned values, a code closure realizes every token in its interpretation. Induct on the code. A variable looks up the saved realizer. Either application uses its finite witnessing list and pushes its operand. At a matching term binder, the new argument realizes the hull of the domain by entailment. At a matching type binder there is no term obligation. An unmatched binder stops. Inducting next on closures starts this argument with references, which stop on every stack. In particular a variable value N(h,[]) applied to a stack of length k has key(h,k) by (70). Unwind the finitely many application witnesses along the stack to obtain stopping.

Stopping need not mean reaching a reference. In the fully probed typed calculation the result is an atom. A λ or Λ with no matching next operation would violate typing. For the gated calculation [FirstPass.peel and advance](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7743072074) establish this same progress test before erasure. Thus there is a Hit. Each head step preserves the applied value by evaluation and substitution. Apply (70) at the reference. The head index is the required one and the final list of operand **values** equals the original one. Determinism of the tick function fixes the whole saved stack.

### Why one marked name has the original type

Here are the details that prevent circular use of the head claim. Prove (69) **without** first assuming that any copy has type T.

Give old free type names the empty value and each old free term name i the value N(2σ(i),[]). Every type over the outside context, including every τ image, then has empty tag. Bound names use their own pushed values. By simultaneous substitution and raw soundness the value of x is N(2f,[]). Reserve distinct odd codes for freshly opened binders of both sorts.

Use a more general comparison. The target is a head code h followed by a list S of bare, individually identifiable names. Their codes are unique among all current names, unlike the possibly merged head code. Suppose the typed term has value N(h,L) where L lists those bare values in reverse order. Recover a literal spine with the indicated operands, a term name of code h as head, and the original type. Obtain conversion to it.

Count one node for every type variable, arrow and universal, independent of indices. Take bounds B for the sizes of declarations of all term names of code h and C for the sizes of declarations of all the term names in S. An empty class has bound zero. Use the measure

    |current result type| + B + C.                                  (71)

Expose just a weak head at the empty stack. The key observation proves stopping as above, and ordinary typing excludes a sort mismatch. The closure calculation reifies by simultaneous substitution. A lookup or push preserves the applied term, while a matched pop contracts one β step. Thus the exposed term retains its type and raw value. No evaluation of all arguments is needed.

* At λa:A apply both values to a new name. Compare the body to the extended spine. Old names lift through the binder. Its new code is distinct from h. The result cost loses |A|+1 and C can grow by |A|. At ΛX open with a new type name. The result cost drops by one and the sizes of the old declarations do not change.
* At a neutral, (70) matches the head and list. A type slot can only give a bare name of the right sort since a compound has empty tag. Proceed along the neutral prefix. Its current type has size at most B. Each type application uses just a variable and removes one universal. At an arrow application the operand has type of size strictly below B. Compare that operand to its bare target name, using head bound C and empty list bound zero. This strictly decreases (71). The recovered head is a term name, necessarily the indicated name by its unique code. This also rules out a type name in this position. The smaller comparisons need no prior equality of the two declarations being compared.
* On return from λ the recovered body ends in application to precisely the new variable. The prefix is the lifted literal old spine. Invert typing, drop the unused assumption from the prefix and contract term η. On return from Λ the recovered body ends in application at the new X. Removing that type slot from the literal prefix recovers its old typing. Instantiation of the lifted universal at X followed by abstraction restores the universal, by capture-avoiding substitution. Now contract type η. Freshness holds on the **recovered prefix**. Hidden annotations of the unreduced term need not have been fresh.

In the Lean test the induction produces [Read](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742525252) on a typed term convertible to the starting term. The two return steps are exactly Read recovery. For S empty this proves the existence and declaration in (69). Two different answers would be separated by (70) under injective term codes. If i did not occur free, varying only its value would preserve the interpretation of x but change that of i. Hence the winning name occurs.

### One stack at every depth

For an ordinary open equality m = f the preceding proof gives Γ(f) = T. For the closed-map form (62) that declaration is already given. Interpret term references by even codes and exterior type names by distinct odd codes. At each Hit the saved head's declaration and stack typing force the order of operations. In the gated form, trace the reference through the saved environments using FirstPass.origin. Previously present references with the required number retain their declaration. All probes of this pass have larger numbers. No fresh introduction can therefore masquerade as this head.

By (70) a type position must contain the actual fresh variable. It cannot contain any compound, an earlier variable or a different current probe. A term position has the fresh reference's value. Tracking this value and the declaration for the next head continues the induction. Descend on the size of the **written child** of the source type. The parent stack is fixed before any child is chosen. This gives [Visit and Recorded](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744191455) from the two map typings and (62), with no Visit hypothesis.

There are two further checks on this inference.

1. To use (69) for a saved argument, run a second interpretation with all free type tags empty. The initial equality holds in this interpretation too. The same steps preserve the applied value. By (70) every chosen position has the required term value again in this interpretation. Any typed split x whose merge unpacks to that closure now meets the semantic premise of the proof of (69). This is Identifies. It works before assuming a raw answer for the child.
2. Such statements must have actual typed inputs. Supply the probes in a context extended by one term and one type slot per operation, with unused slots padded. Reify the very same Hit. The applied starting and final expressions have the same type and are convertible by head β. The loose Apply relation permits arbitrary type operands. To strengthen it, evaluate both expressions with distinct values for **all** free names. The starting probes are literal. Equality with the required head on these probes and (70) force the final syntax at every type position to be exactly that variable. This is exactAfter. Typing inversion at every selected term position now gives an actual typed argument. Its type retains all constructors of the written child. The comparison with empty tags gives its raw answer and the equality of declarations. Repeat with that actual argument. In [Actual](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744703124) each child comes from a Held proof at a position of the same final expression.

The same deterministic Hit underlies the separate FirstPass.Recorded witness after erasure. This makes no claim of uniqueness of gate decorations.

### Locating the contributing leaf and comparing replays

Number variable leaves from zero in left-to-right order, counting even bound occurrences. With g = length Γ, give each leaf a row of g copies of the respective declarations. A free occurrence of i at leaf b receives k = i + g b, with the usual lifting inside binders. Leave bound indices alone. Typing is preserved since the row entry has the old type. The name map k ↦ k mod g restores the original term by induction through both binders. The free occurrence has i < g, so k determines its unique leaf b = k div g. If g is zero, a raw variable answer is impossible by the occurrence property. Thus a selected leaf always has g > 0.

Apply (69) to this simultaneous split. The recovered copy occurs exactly once. By the head result the separately marked term actually returns that copy after probing. [select and actualLeaf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7744883418) give this construction for any typed variable answer and at every node of Actual.

Now erase all type syntax, including Λ and type application. Both type rules become literal equalities. Term β and η remain valid. Interpret the erased closure using N(i,[]) at reference i and retain only term arguments in the stack. The applied value is unchanged by every ordinary tick. A type step has no effect, a term pop uses ordinary evaluation, and a push only changes the presentation of the application. Reification gives the same value by the simultaneous substitution lemma for this erasure.

If x answers i, the erasure of x[id,ρ] has value N(ρ(i),[]) by substitution. Thus at any replay as in the statement, (70) forces the final reference to be ρ(i). Gate jumps erase without a tick, so this applies to any completed FirstPass.Exec reaching a reference. In particular one can group occurrence numbers by region, identify all copies of an original variable, or leave all copies distinct. A second successful typing with the same marked erasure cannot select a different occurrence. This comparison is independent of how many previous labels were used. Matching erasures **after** forgetting the very distinction to be tested would only determine the merged name.

### Stress tests and exact inputs

The one-thread test uses Lean 4.33.1 through stdin. Its first question was whether both raw η rules allow the exact ordinary traversal without any assumption about typed intermediate terms. Its second question was whether merging names could hide the declaration or identity of the contributing occurrence. Both implications checked. The following controls are included in the final block.

* For I=∀X.X→X, take p:I. Use ΛX.λy:X.(((λh:X→X.p)(λz:X.z))[X]) y. The annotation mentions X until the inner β step. The derivation uses both η rules. Further apply the polymorphic identity instantiated at I to this expression. The answer is p. Insert the reverse and forward β steps through (λh:I→I.p) p in the conversion. This detour has no type in that context. The ordinary traversal still follows. With no probes the initial Λ itself admits no Hit.
* The two projections on p,p yield the same raw merged answer. Their separately marked answers are leaves 1 and 2, since the bound projection body occupies leaf 0. A second comparison uses (λy:B.s) q for s:A, q:B. Send both types to I and merge the free variables. The selected declaration before merging is A.
* For f:∀B.A, the term ΛY.f[A] has the same type and the same term erasure as f. It fails the raw equation. Application to a fresh C would equate f[A] and f[C], separated by (70). This refutes replacing (69)'s premise by equality of term erasures. For the same reason a loose reification with unspecified operands did not suffice. The final test uses exactAfter. The first tree with nested existentials failed the inductive check. ActualSlot supplies the child witness in the mutual definition.

The [input assembler](../experiments/overnight-return-r2/identity_input.py) uses support at [1e56538](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/1e56538278a38a7f0febfc3c415af91aa089a82e/formal/FrontierResearch) and the linked public issue blocks. It checks the SHA-256 of each stage **before** emitting any source. The model changes are confined to the stdin input. SystemF.lean is unchanged. No imports need building. The stored blocks are exploratory inputs.

```sh
set -eo pipefail
python3.12 -B experiments/overnight-return-r2/identity_input.py all |
  (cd formal && ulimit -t 18 && LEAN_NUM_THREADS=1 lean -j 1 --stdin)
```

Python 3.12.5 and gh 2.92.0. I read back the public blocks, reconstructed the input with that command and checked all 21 printed axiom reports. They use only propext, Classical.choice and Quot.sound or a subset. The `all` input SHA-256 is `113261e134eec96f402bb17ecf9171414bba3b049784e6d966d884bc746fe786`. The line ranges below refer to that exact input.

| Lines | Check |
| --- | --- |
| 96–127, 575–596 | Open typing, raw conversion and the soundness induction |
| 1276–1318, 1391–1455, 1551–1848 | Mixed Shape, Visit and Recorded, (70), stopping and the two root conclusions |
| 2082–2132, 2638–2650, 2864–3070 | Both η returns, typed weak head, (71) and split reflection |
| 3074–3138, 3259–3308, 3396–3406 | Same marked answer, deterministic Hit, all picks and exact type operands |
| 3589–3717 | Typed reconstruction from both map typings and (62), or any open variable equation |
| 3719–4050 | Leaf allocation, mark recovery, comparison with a second completed run |
| 4051–4164 | Positive and negative controls |

**Scope for (66)–(68).** This supplies the ordinary variable, arity, type and occurrence facts in both cut arguments. To invoke (69) for (66) one must still show the proposed regional typing and that merging restores the specified residual. For the [second comparison](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/8d16281293f59523da3f0012b9b4bb73c59ddb6a/notes/global-parity.md#L268-L318) one must still establish the existence and initial correspondence of the projected execution and the history of its later probes. No equality of transfer lists or order bound follows from term erasure. The next test is to derive that correspondence for a copied inner gate whose earlier assignments are not retained. This check does not certify the global proof or settle TLCA #17.
