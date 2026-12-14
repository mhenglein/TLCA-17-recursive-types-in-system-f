# What finite layers can test

14 December 2026 · 17-ARBITRARY · A108 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7694827508)

## Route before implementation

Suppose a proposed descent uses the split H(T) ≤ T of [C100](../research/claims/C100.md) to derive that one fixed encoder and decoder must work on arbitrarily deep input trees. Does that requirement already force a contradiction? Test the same programs on all layers, on arbitrary mixtures in the first map and on an unrestricted free input. Neither of the last two tests should be inferred just from the first one.

A first proposal was to fold into O + H(U), with O = ∀Z.Z, splitting leaves and nodes. Reading back [C028](../research/claims/C028.md) showed that the mechanism already exists for general actions. Use its product state and its exact proofs instead. Although the final decoding of layer n depends on n, its **outermost** decoder D is fixed. For F with action F(f), seed R and U = ∀A.(R→A)→(F(A)→A)→A, let E = node, L = rebuild, D = out, Bₙ = code n. The earlier results give

    L(Bₙ x) = Bₙ x
    L(E t) = E(F(L)t)
    D(E t) = F(L)t.

Hence D(E(F(Bₙ)t)) = F(Bₙ)t on a variable by triangle. This generic observation alone is immediate from the old laws. Specialize explicitly to H using the handler adaptation from C100. Take R = O, with O→H(O) by empty elimination and H(O)→O by a step returning j(p[I] id).

Next try to show that this one D actually recovers raw requests at **all well-founded mixtures** of these layers. For a request h[A]s = s[b] j ⊥ p it suffices that L(j x) = j x on every closed graph x. At the leaves permit Bₙ applied to arbitrary closed graphs, with n varying by branch. At the inner nodes permit E h whenever j returns generated graphs. Include bottom if L is strict. Derive the exact choice for these requests by typing, including a shared predicate for every closed input. These are graph equalities, separate from the open syntactic conversions.

Finally try to defeat every decoder at E. Trigger a nonbottom graph z[A] f g only when g is greatest. Use two different first maps constant at z and bottom. In the output E the same g sees the transformed first map and consumes the result. The trigger either never fires or forces identical outputs. A recording handler should separate the original requests. This is a test of a proposed general descent using arbitrary mixed input depths. No exclusion of all other E would follow.

## Checked outcome

For P(X) = ∀Z.Z→X set H(V) = ∀A.(∀X.(X→V)→(X→A)→P(X)→A)→A as in [C100](../research/claims/C100.md). Here U denotes the closed type

    U = ∀A.(O→A)→(H(A)→A)→A.

The action H(f) precomposes the handler's first map slot by postcomposition with f. [Action.lean](../formal/FrontierResearch/LayerRecovery/Action.lean) proves the System F typings, compatibility with substitution at the object variable, and both functor equations on open inputs with closed maps. The seed maps from the proposal have the required types. Write fold(A,l,g) u = u[A] l g. Then

    E t[A] l g  = g (H(fold(A,l,g)) t)
    B₀ x[A] l g = l x
    Bₙ₊₁         = E ∘ H(Bₙ).

Take D and L to be the second and first projections of the C028 fold into the Church pair U × H(U). On a leaf B₀ x this fold returns a constructed pair with first component B₀ x. On E t it returns a pair with components E(H(L)t) and H(L)t. No general pair η is used. [Levels.lean](../formal/FrontierResearch/LayerRecovery/Levels.lean) applies the old triangle to these equations. For every n and a free t:H(Hⁿ(O)) the very same E and D satisfy

    D(E(H(Bₙ)t)) =βη H(Bₙ)t.

The inner map H(Bₙ) depends on n. The conclusion is an immediate consequence of the old generic equations once the H action has been supplied.

### A first map need not stay at any fixed level

The remaining tests are in the unmarked structural graph model of C100. In formulas use the same letters for graphs of closed terms under the fixed assignment of [Slot.lean](../formal/FrontierResearch/CarrierAmplification/Slot.lean). Graph equality is asserted on the nose. There is no typing hypothesis on free graph arguments other than closedness under entailment. Put

    h(b,j,p)[A]s = s[b] j ⊥ p.

The [raw action equation](../formal/FrontierResearch/LayerRecovery/Semantic.lean) is H(f)h(b,j,p) = h(b,f∘j,p). It holds for arbitrary closed graphs supplied as the action's two type arguments. It follows by evaluating the handler on the actual four arguments. Graph η identifies extensionally equal maps on all closed inputs.

Define Tree inductively by the following clauses.

* Bottom belongs.
* Bₙ v belongs for any n and any closed v.
* E h(b,j,p) belongs for closed j,p if j x belongs for every closed x.

The induction uses neither a bound on n nor uniform finite height. [Trees.lean](../formal/FrontierResearch/LayerRecovery/Trees.lean) shows L y = y throughout Tree. At bottom the fold and projection on bottom return bottom. At each level use the old open equation. At a node the induction gives L ∘ j = j, so H(L) leaves the request unchanged. Consequently **D(E h) = h** for each such request. For legal b, under any of the C100 menus for E and D, E h passes U iff **one** predicate at b supports j and p on all closed inputs. This follows from both typings and exact recovery at h. The statement does not require the children to pass U.

### A limit where raw recovery persists

[Cycle.lean](../formal/FrontierResearch/LayerRecovery/Cycle.lean) uses

    B(x) = E h(I,λ_.x,⊥)
    x₀ = ⊥,    xₙ₊₁ = B(xₙ),    z = ⋃ₙ xₙ.

These are graph operations. B is monotone and each output token depends on finitely many input tokens. Thus the sequence increases, z is closed and B(z) = z. The proof reuses Height.chain with an adapter reading its constant payload at two bottom inputs. Each xₙ is a Tree. Continuity of application gives L z = z because every finite demand on z is met in some xₙ. Applying the action equation again yields D z = h(I,λ_.z,⊥). This gives one explicit infinite branch outside the induction premise on the displayed presentation.

In every C100 menu for E and D all finite xₙ pass U. At each successor the bottom-only candidate at I suffices. I cannot be wide for E. Yet z fails U, hence its constant first map fails at bottom for every possible candidate. [Observe.lean](../formal/FrontierResearch/LayerRecovery/Observe.lean) tests a putative z at O with the well-founded tree candidate, bottom leaf handler and the algebra

    g(t) = grow(t[O] (ΛX.λj r p. j ⊥)).

Every candidate includes bottom. Hence this algebra passes, since grow makes a single node all of whose children are its argument. Calling z with these inputs would give a well-founded value w = grow(w), impossible. This also proves z differs from every xₙ. We have neither a System F term defining z nor membership of z in U.

### Two admissible inputs that no decoder can recover

Use the [C028 marker](../formal/FrontierResearch/Tower/Branch.lean) M[A] l g which returns the greatest graph if g contains the ground token, bottom otherwise. A closed graph contains ground exactly when greatest. Compare

    h(O,λ_.M,⊥)    and    h(O,λ_.⊥,⊥).

Both pass H(U) in every menu above. For M to pass U, the only interesting case is a passing greatest algebra g. Since bottom passes H(A), g on bottom then witnesses that greatest belongs to the answer predicate. For the two requests use the bottom-only candidate at O. [Signal.lean](../formal/FrontierResearch/LayerRecovery/Signal.lean) checks these facts.

A recording step separates the requests by their first maps. Nevertheless E produces the same graph. Test at arbitrary closed A,l,g. If g is greatest it absorbs the result. Otherwise the fold of M under those arguments returns bottom, just like the fold of bottom. Thus the transformed first maps coincide. [Collision.lean](../formal/FrontierResearch/LayerRecovery/Collision.lean) rules out **every decoder for this E** using the inverse equation on these two closed graphs. The graphs need not denote programs.

This shows why testing unbounded depth and one shared predicate on the inductive family can miss a failure even on admissible inputs. The same algebra both interprets the child and consumes the surrounding layer here. A general encoder might give the child a different algebra. Can one force a collision through a finite chain of such changes, allowing the encoder to revisit earlier handlers?

## Ordinary extension to countable ranks

This section is outside Lean. It checks that the branching in Tree is genuine. Work throughout with closed graphs and any C100 menu for E,D. Give bottom and level images Bₙ v rank zero in a tree presentation. At an E-request node take the supremum over closed x of the ranks of j x plus one, with the successor taken inside the supremum. Consider the **minimum** rank over all well-founded presentations.

There are passing examples of every countable rank. Here are the details needed to prevent a different presentation from collapsing the depth.

* Bottom is outside every level image. Supply the greatest graph for both fold arguments to see that each level image produces greatest. An E image is outside the initial level by using a greatest leaf map and bottom algebra. Higher levels can overlap.
* Suppose a Tree node E h equals Bₘ₊₁ v for h = h(b,j,p). Applying D gives h = H(Bₘ)v. Let Aₘ = Bₘ ∘ decodeₘ, with the complete level decoder from C028. Then Aₘ Bₘ = Bₘ by the open level equation, hence H(Aₘ)h = h by functoriality. These conversions hold on arbitrary closed graphs. The raw action equation and a recording handler force Aₘ ∘ j = j. Thus **every** child would lie at level m. One child outside all levels rules this out.
* Among Tree node presentations, recovery by D followed by recording makes the first map unique. Thus when the node is neither a level image nor bottom, no alternative tree can lower the required supremum. Such a node with a closed request cannot be bottom, since supplying greatest for its algebra gives greatest.

Start at bottom. At successors use the constant child map to the preceding example with tag I and bottom payload. This remains a passing graph by the bottom-only choice, and the preceding observations force the successor rank.

At a nonzero countable limit take a sequence of earlier positive-rank examples cofinal in the limit. Choose distinct legal width-zero tags τᵢ, for instance successively longer runs of universals ending at the innermost variable. Dispatch on their keys. With no hit return bottom, with one hit i return the ith example, and with two or more hits return E applied to greatest. This is a graph operation. Take the union of outputs selected by single keys and add the last output on every pair of distinct hits. Each token has finite support. The extra output absorbs every selected graph by monotonicity since each is an E image. It is itself a level image because mapping H(B₀) over greatest gives greatest.

Use this dispatch as j, outer tag I, and payload p[t]u = t on raw tag inputs. The candidate consisting of bottom and all structural codes is available at I because E has a type operand of width at least one. It supports the reader and j, as a single code has at most one hit. Thus the node passes. Every adequate candidate contains all selected codes by applying the reader to bottom at each τᵢ, where all candidates are allowed. The cofinal branches are compulsory. The previous noncollapse argument gives exactly the limit rank. This supplies well-founded tests beyond a common finite depth, separately from the infinite branch in the checked example.
