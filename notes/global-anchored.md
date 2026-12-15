# Paths beginning at an external type parameter

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7729553353) · local 09681a44a1a8b80c06cf130279e29e43cf4816fa, main 2df31f1.

## Route

Count [every group on a path](global-pass-parents.md#a-path-bound-without-collapsing-repeated-signs) reached from a free variable throughout the calculation of an arbitrary open retraction. Test this on the [two-parameter absorption proposal](global-absorption.md), including unused variables and substitutions by types depending on the parameter. Check whether opening an arbitrary existential carrier leads to just such an obstruction or whether an older assignment can cover the new parameter. Test the open equations, reader controls and previous counterexamples to stronger claims. Seek a contradiction at arbitrary carriers or a construction, pivoting at the exploration limit.

## A relative path bound

Let U and V be finite types with a common permitted list of free type variables including B. Some of the variables need not occur. Use a retraction U ≤ V in this context, allowing b:O, with an open composite equal to identity. Both programs may use B. Replace any extra term assumptions by defaults first.

Use the [group graph](global-dependence.md#a-finite-graph-of-choices) and put a source at B. A first group on a path from this source must have B occurring free in a term domain assigned to that group. Let h_B count the greatest number of groups on any such path. Count even repeated signs separately. A free B at a result atom alone gives no first edge. Write zero when there is no path.

**Claim.** h_B(U) ≤ h_B(V). There is no restriction on the type arguments chosen by either program. In particular the contribution in V must be attached to its **written** B, even if the decoder supplies many operands involving B before the source path begins.

The same statement applies if several inputs Vⱼ mediate the identity. Use the maximum of their heights. In this version a term at each Vⱼ depending on the free x:U is supplied to one observer with all those inputs and no other access to x. One can also separate the copies of x in the usual way. After merging names the short normal form is x. Before merging it is therefore one of those names. Default the other copies to recover a single retraction.

### Proof

Fix a source path G₁,…,Gₖ of positive length. Traverse the open identity as in [the branch comparison](global-pass-parents.md#a-game-on-the-whole-segment), with V public and the earlier free B shared by both parties. For the first segment take the **whole branch from the beginning** to the spine of Gₖ, including all earlier openings. All public predicate choices are thus in the game, except that we pin the indicated transfer paths. On every external spine use input bottom except at the tested term argument. Fix all free type codes at O with unrestricted menus there. The canonical arguments used earlier go through with a common assigned predicate for B. In particular an unpinned type application with actual operand B may choose **any** permitted predicate. The canonical player uses the common predicate there when sending B from its own free context. We do not require that of the opponent.

On each component of choices in the first segment the signed counts for all members of G₁ through Gₖ are equal by [conservation](global-pass-parents.md#counting-from-the-two-ends). Choose a component with positive common count. We claim it has a public gate mentioning B free in the written domain and also a choice of that component. Take a member X of G₁ sharing an assigned child with B. At this child use the equality test on the two independent rows of X and B. Use the prefix of the segment ending there. If the selected component splits on restriction to the prefix, choose a part with nonzero count for X. Its needed gate suffices.

Suppose that part has no such gate. Shift the pins of its X transfers as in [the index shift](global-pass-parents.md#shifting-the-indices-in-one-component). All other varied X pins are unchanged. The factors containing a shifted pin are independent of the row at B. Indeed the only possible occurrence of that row in a gate is through the written free parameter B. Other type assignments, including older active commitments at type expressions involving B, are played variables or independently fixed pins. All graph values and codes are fixed, including the comparison graph. The menus do not depend on the row. A gate with no played slot or pin from this part is in other factors. As in the finite factorization, there is no edge from dependence of a player's strategy on another choice.

Now choose the homogeneous set for the changed factors first and assign B the relabeling of height zero. The forward pins win and the backward pins lose by comparison with B at the nonzero final height. The factors affected by the shift have identical truth values since they did not need B to select the homogeneous set. The other factors have not changed. This proves the required incidence.

At the participating activation for this gate, B therefore reaches the public group of its choice directly. It also reaches the shallowest group of the component directly. To see this, the latter group reaches the participating one by [common ancestry](global-pass-parents.md#common-ancestry). Along a last edge into a group with that B occurrence, the previous group's variable occurs free in the child witnessing the edge. At the **previous** spine this variable and B thus both occur in the child leading down to the later spine, even if B occurs below a different child of that later spine. This propagates back up the path.

Starting with this component, restrict successively to the suffixes beginning at G₂,…,Gₖ. Choose positive subcomponents as in [the absolute bound](global-pass-parents.md#a-path-bound-without-collapsing-repeated-signs). Their shallowest groups are strictly descended in sequence, since the first shallowest opening occurs no later than the pass of G₁ and the later shallowest openings occur at the passes of G₂,…,Gₖ. The public path now begins at B and has at least k groups. This proves the claim.


## The proposed absorption cannot use its second parameter

For arbitrary W(X,P) with no other free variables write

    F(B) = ∀A.(∀C.W(C,B)→A)→A.

Let h₁ and h₂ be the respective heights at X and P in W. Let P₀ be any closed type. If P actually occurs in W, then

    h_B(F(B)) = max(1+h₁, h₂)          h_B(W(B,P₀)) = h₁.

Indeed B reaches the outer A through the handler. When X occurs it also reaches C through the W field. C reaches every group with an incoming edge from the first variable in W. The only use of A within the handler is at its terminal, so there is no A to C edge. Every further first entry from B inside W is through the second variable. If X does not occur then h₁=0 and A alone provides the required one. Inserting P₀ on the right cannot connect its internal binders to B. Even when two result spines concatenate, no inserted argument mentions an old binder and no old argument mentions a new one. No choice about the size of P₀ enters the argument.

Thus there is **no open retraction F(B) ≤ W(B,P₀)** for any such W. This excludes [equation (1)](global-absorption.md#a-sufficient-equation) even without the projection being uniform in P₀. It rules out the example with sign counts (1,2) there and all larger such examples. The only remaining case of this particular proposal has no second parameter. Then the anchored source height is zero and the outer existential binder of its proposed carrier ∃B.F(B) is vacuous. Such a carrier cannot be minimal by [pruning](global-pruning.md#removing-vacuous-type-slots). This does not prove that the degenerate equation fails in isolation.

### What if a variable disappears?

Here is an independent consequence useful for the degenerate case. If U does not mention B and U ≤ V(B) at a **free** B, no visit in the open identity can have public terminal equal to the free B. In a surface walk all actual terminals are at a freshly introduced variable of U or another free variable of U. In a private case they have the compound type of a marked private choice. In neither case can a free B at fixed type assignment be the public result. A binding given B at a local application is distinct from a fresh variable or a compound too. This reasoning uses [the original traversal](global-pruning.md#proof-including-the-private-work) without moving the cases.

In particular the root result of V cannot be B. Remove every arrow whose domain spine ends in the free B, with all its descendants. At the public interface use the [projection and insertion](global-pruning.md#a-finite-partial-identity-is-enough) for this mask. All exterior passes are retained. The new type V₀ is free of B since every occurrence is a terminal. Hence U ≤ V₀, specializing B to O in the terms. Also V₀ ≤ V(C) uniformly for every C. For W using only its first parameter in the proposal above, (1) therefore implies F ≤ W₀. We have W₀ ≤ F as well, by inserting at C=O, packaging there, and observing any C with the uniform projection. The split Z(F) ≤ F follows using the field e[O] and projecting a package at C with d[P₀][C]. Thus Z(W₀) ≤ W₀. This reduces that degenerate proposal to a strictly smaller carrier than the original nested existential, not to a contradiction.


## The exact question at an arbitrary existential

Take any list of finite fields Vⱼ(P) with P allowed free in either sign. In this paragraph P can denote a list of type variables. Write

    T = ∃P.V(P) = ∀A.(∀P.V₁(P)→…→Vₘ(P)→A)→A

with no A in the fields. For closed U and b:O, **Z(U) ≤ T is equivalent** to the existence of closed type operands Q and terms in this context

    iⱼ : U → Vⱼ(Q)        d : ∀P.V₁(P)→…→Vₘ(P)→U
    d[Q] (i₁ z)…(iₘ z) =βη z                                     (3)

at an independent variable z:U. Thus the decoder is general in the hidden types. Only the displayed substitution has an identity law.

Given (3), encode p:Z(U) at A,k by p[A] (λz.k[Q] (i₁ z)…(iₘ z)). Decode at Y,f by opening the package at Y with handler ΛP.λv.f(d[P] v). This gives p[Y] f. Conversely [isolate the application](global-leading.md#separating-the-type-of-the-answer). Since the leading A only occurs positively in the handler, [remove any tail](global-cps.md#moving-a-tail-back-into-the-original-slots) and use A=Y. We have (E p)[Y] a(Y,f)=p[Y] f. Specialize p to ΛR.λl.l z, still **before** changing the fresh answer or f.

Normalize E on this pure input at generic A,k. The head at A must be k. A free z or b head would survive the substitution, whereas the answer must have head f. Thus the body is k[Q(A)] w₁ … wₘ. Now set Y=U and f=id. This makes Q=Q(U) closed and d=a(U,id) polymorphic in P. Use the wⱼ at A=U with k=d as iⱼ z. Equation (3) is the very specialized equality at z. It is important to specialize the **pure input observation** giving f z. Opening an arbitrary unknown Church existential at its own type with the packing handler need not give that existential by conversion.

### The hidden choice cannot use its own attached path

For clarity take a single P with some free occurrence in a field. Put k = maxⱼ h_P(Vⱼ). For U=T a solution of (3) requires a directed path of length at least 1+k in a **written field** starting at a group **not reachable from P**. In the comparison for (3), call the freshly introduced exterior hidden variable B. Every component with nonzero count for B on the branch below has its shallowest activation at such a group.

Here the public types are the fields with P abstract on the d side and Q on the supplying side. Treat Q as a private choice on the supplying side and P as a variable on the receiving side. Its canonical predicate is fixed before the first pass. One can derive exactly this situation by mediating the identity through the package at Q, opening at result U with d. The initial package calls are independent of the exterior answer and handler, and occur before the fresh hidden B. In particular no public constructor lies inside Q. The earlier assignments to P and the answer at U are not new choices in any of the suffixes.

In T take the path from B through a maximizing chain in a Vⱼ(B), starting with the B group itself, with just B if k=0. Use the [successive suffix argument](global-pass-parents.md#a-path-bound-without-collapsing-repeated-signs) from the B pass through the last group. One can start with **any** nonzero count by choosing a nonzero part at every restriction. Conservation and ancestry need no sign assumption for this. The resulting public path has at least 1+k groups. It lies in one field since different field roots have no common choice from the segment on their public ancestry. If the first group were reached from P the field's height at P would already be at least 1+k, a contradiction. Indeed no participating gate in such a component mentions the initial P together with a choice of the component, by propagation up to its shallowest group.

For instance if V(P)=∃C.W(C,P) with both parameters used, then the immediate C binder is **not** eligible. Its group is reached from P. Neither are its successors. Additional, detached groups of larger height could still work. This locates an obstruction even when the retraction is not of the proposed shape (1).

### Lean test

Does the hidden point and function construction give both the open observation and the specialized pure-input equality using the same decoder? Take U=I=∀X.X→X, without b. Check both maps and the applications in the free contexts with Lean on stdin.

```lean
import FrontierResearch.FiniteSpecialisation.Check
open F17 F17.Tm F17.FiniteSpecialisation.Check
namespace HiddenFields17
def A : Ty := .var 0
def I : Ty := .all (.arr A A)
def K : Ty := .arr I A
def ZI : Ty := .all (.arr K A)
def V : Ty := .arr A I
def H : Ty := .all (.arr A (.arr V (.var 1)))
def T : Ty := .all (.arr H A)
def enc : Tm := lam ZI (gen (lam H (app (inst (var 1) A)
  (lam I (app (app (inst (var 1) I) (var 0)) (lam I (var 0)))))))
def d : Tm := gen (lam A (lam V (app (var 0) (var 1))))
def pureZ : Tm := gen (lam K (app (var 0) (var 1)))
def atI : Tm := app (inst (app enc pureZ) I) d
def atY : Tm := app (inst (app enc (var 1)) A)
  (gen (lam A (lam V (app (var 2) (app (app (inst d A) (var 1)) (var 0))))))
set_option maxHeartbeats 600000
theorem typed : Has 0 [] enc (.arr ZI T) ∧ Has 0 [I] atI I ∧ Has 1 [K,ZI] atY A :=
  ⟨sound (by rfl), sound (by rfl), sound (by rfl)⟩
theorem equations : Conv atI (var 0) ∧ Conv atY (app (inst (var 1) A) (var 0)) :=
  ⟨(norm 12 atI).property, .trans (norm 12 atY).property
    (.app .refl (.eta I (var 0)))⟩
#print axioms typed
#print axioms equations
end HiddenFields17
```

Ran on 09681a4 from `formal/` with `lake env lean --stdin`, one thread, using checker blob e13a6441a36b6abf18b58fcd5dc02a5fdb3bc6f8. Lean accepted both proofs. Axiom reports were `[propext, Quot.sound]` for typed and `[propext]` for equations. In atI the free variable is z:I. In atY the variables at indices zero and one are h:I→Y and p:Z(I). These are positive examples with different source and target carriers. No general implication has been checked in Lean.

### Concrete tests

On the same local base plus these additions with Python 3.13.13, `python3 -B experiments/global-projection/anchored.py` gave the following tests. The same package with fields P and P→U worked at U=∃C.C. Dropping the payload or the function in that calculation failed, even though only the payload contains z. Opening an independent variable with the packing handler failed to give that variable. The actual Joint and Binary terms still give recovery and iteration at their reader bodies. Neither has fields of (3) as the exposed interface.

The relative graph computation gave the two claimed heights for all 6,835 types through eight nodes with X,P allowed free, counting each variable occurrence, arrow and universal once. Of these, 707 use neither variable, 1,704 each use just one specified variable, and 2,720 use both. The earlier sign example gives 3 against 2. This tests the combinatorics, without testing the general reduction from arbitrary terms.

## What can actually be deleted in (3)?

Separate the copies of z in the iⱼ by **field**, retaining just the one whose name survives. Supply defaults for the others. Mark each occurrence of each P in each field, transporting it from Q to a fresh P before giving it to d, exactly as in the [leading comparison](global-leading.md#the-fully-marked-result). Use distinct u and v for every occurrence. Normalize with β and the indicated cancellations. The result is z up to η, with no residual maps. Indeed specializing at identities and contracting map wrappers leaves a β-normal form as before. No type operand involving a marker can disappear under η, and no such operand is in the short answer. Read the ordinary heads at the P-free type U and its subgoals. A v would require a neutral at P with ordinary head, impossible in the absence of such type operands. A u cannot give these goals.

Join two fields if their occurrences supplied opposite ends of a recorded cancellation. Keep just the component of the surviving field. This preserves (3). Use the retained iⱼ unchanged. In the new generic decoder at R instantiate d at Church pairs R×Q, component by component for a list of parameters. Give each retained field at R by structural transport through the first component. For every discarded field supply its fixed value iⱼ at Q with the input defaulted, transporting it through the second component. Use the matching projections and insertions, filling the other component from b. At R=Q every recorded pair gives identity. The changed expression thus again gives z. At U=T deleting whole fields gives the usual smaller carrier T′ ≤ T by [pruning](global-pruning.md). Applying (3) with source T still gives Z(T) ≤ T′. Hence a minimal existential carrier has a connected graph of fields for every such calculation.

In fact every occurrence of P must participate in a recorded cancellation at a minimal carrier. Otherwise take the map at that position to be constant, using b at its result at P=Q. This preserves all recorded steps. Consider the spine ending at that occurrence, including the whole field if appropriate. The transport at that spine now has constant output, ignoring every input, even when its sign is negative. It factors through deletion of the entire domain having that spine. In detail take the ordinary structural projection and insertion on the surrounding field. At a deleted positive domain the decoder uses the inserted default. At a deleted negative one the encoder's projection supplies the default. Choose the default at the whole dropped spine to be Λ…λ….b[P], instantiated at Q on the encoder side. This agrees with using λ_.b[Q] at the unused marker, including under the introductions. At all other leaves the transports are identities. Thus projecting the iⱼ and precomposing the generic d by insertion gives (3) on the smaller list. For a deleted whole field choose the same default at its entire spine. The same T′ ≤ T and Z(T) ≤ T′ argument applies. No requirement that the whole *term* at a retained field be independent of Q follows.

### A connected pair cannot in general be reduced to one field

An example from independent review uses U=Z(I), V₁(P)=Z(P), V₂(P)=P→I. Take Q=I, i₁ z=z, i₂ z=id and d[P] v g=Z(g) v. This satisfies (3). Neither singleton can satisfy (3) at **any** closed Q.

Indeed for either field alone, P has just one sign. So no cancellations are possible. In the Z(P) field one can replace the positive transport on P by a constant default. This factors through I via

    v ↦ ΛA.λa:A.v[A] (λ_:Q.a)
    w ↦ ΛA.λk:P→A.w[A] (k (b[P])).

For P→I the constant negative transport factors through I by evaluation at b[Q] followed by introduction of an ignored argument at P. Either gives Z(I) ≤ I, contrary to [the path bound](global-pass-parents.md#a-path-bound-without-collapsing-repeated-signs), since h(I)=1 and h₀(I)=0. Thus even the best choice of hidden type cannot generally compensate for removal of a connected field.

The same script (SHA-256 `94142f25e92f8e6a3bed5b95d6690dac271c9bce0b897ee1f13629f647bc176c`) checks this second example, the one required cancellation, both factorizations and failure on defaulting the hidden point. Across both examples and the controls there were 18 checks and 271 cached contractions against a limit of 20,000. The auxiliary marker normalization has no separate fuel counter. Independent reviewers checked the relative comparison, the absorption calculation, (3), the new path, component and occurrence deletion. Review supplied the second example and clarified the order of opening the package. These arguments are ordinary proofs relying on the earlier graph and traversal lemmas.

**Open.** The hidden slot in (3) can carry messages between several fields. Every one of its occurrences must be used in a minimal solution, yet its own attached path is too short to carry the exterior copy directly. Can a detached component do that work while retaining all its own information? For a general carrier even the answer type can occur among the fields.
