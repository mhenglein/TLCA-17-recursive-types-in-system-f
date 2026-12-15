# Can the same returned value be needed at every depth?

15 December 2026 · 17-RETURN-R2 · [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721729269) · draft ordinary argument based on c0528d5.

**Update on repeated activations.** [The continuation](#continuation--can-a-binder-serve-itself-and-its-ancestor) shows conditionally that **any** closed one-map solution yields closed full G programs at a possibly new type where the same inner binder supplies both itself and the outermost result binder. It uses all the open arguments. The smaller-payload examples below do not give the assumed solution.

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
