# How much of the test can the real iterator simulate?

14 December 2026 · 17-ARBITRARY · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7694072282) · [C100](../research/claims/C100.md) · Base 5f6a7f0bb6485890e74129b048f7059c8a647073

## Route before implementation

Take U = Joint.N. Let K(A) = ∀X.(X→A)→P X→A and M = ∀A.K(A)→A. Reorder the actual iterator to I : U→M. Try to construct an open section η : M→U using the iteration field of the package, verifying I(η m) =βη m on the variable m.

    η m[A] h = m[A] (ΛX.λf p. h (ΛB.λu v l.
                 u (l (ΛZ.λz.v (f (p[Z] z))) (λk.k[X] (v ∘ f) p))))
    e t = η (ΛA.λk.t[A](ΛX.λj r p.k[X] (λx.I(j x)[A] k) p)).

Can this typed e : H(U)→U pass the actual two-tag union test simultaneously for all menus without a split? Try projecting the two requests through I. At k[t] f p = record(t,f,⊥,p), let J(x) = k[c] ⊥ (copy x). Exclude J(x) for closed x outside the union at c, and exclude k[b] J (echo c). Check record equality and empty and coincident tags. The upper membership direction should require only typing of e. The aim is the exact graph query(e,b,c), not just some raw graph with the same property.

Then challenge this e with an arbitrary j. A possible bad z[A]h is h q, where q[B] f g l = f (l (copy top) ⊥). The iterator should see bottom and the original decoder should expose top. Test request b identity (copy z) in the unrestricted policy. The semantic cut may have an outsider for the iterator and no possible candidate supporting identity. This would separate the union test from the exact first map condition, in addition to [C097](../research/claims/C097.md) excluding a full solution at U.

## Generalization before implementation

A projection with a section can simulate the direct test without using anything else specific to Joint. Let π:U→M and η:M→U be any closed pair with π(η w) = w on a variable. Use the same formula for e with π in place of I. Include the type operands of π,η in the fresh-label bound. In the graph interpretation π ⊥ = ⊥ by monotonicity, since π(η ⊥) = ⊥. Test the full two-tag query at **all** such carriers. This is a route toward identifying which semantic tests still have to distinguish a genuine split from a simulation regardless of carrier.

As a first challenge, take distinct unrestricted tags i,j and a further private b admitting just the two candidates consisting of bottom and one of the codes of i,j. For r = i,j define zᵣ[A]k to return greatest just at A = r and bottom elsewhere. Both fail M. Dispatch their images η zᵣ on codes, returning bottom at bottom. Under each fixed outer test of M the encoder can choose one tag different from the current answer and meet the first map condition for this single test. Thus the encoder passes when p is bottom. Neither candidate supports a map into U, since π recovers the two failing probes. Try also the singleton challenge on Joint from the initial outline.

## Checked outcome

The [section](../formal/FrontierResearch/IteratorSection/Section.lean) works. With M as above and π the reordered Joint iterator, the displayed η has type M→Joint.N. Substitution in π(η m) selects the second field of the supplied package. Its handler on f,p reduces to k[X] (λx.f x) p. Term and type η now give k and then the open variable m. The proof checks this conversion with the original runI. Below I denotes the type ∀Z.Z→Z and O the type ∀Z.Z.

Assume **any** closed U with closed η:M→U and π:U→M such that π(η m) =βη m on a variable. The encoder has type H(U)→U. Explicitly use

    core(t)[A] k = t[A] (ΛX.λj r p.k[X] (λx.π(j x)[A] k) p)
    e(t)         = η(core(t)).

The [typing proof](../formal/FrontierResearch/IteratorSection/Encoder.lean) is uniform in U and does not require a decoder for e. Work in any C100 menu for e and π, so the operand bound for e also covers η. On closed graphs π(η x) = x by the raw interpretation of the open equation. By monotonicity π ⊥ lies below π(η ⊥) = ⊥. This strictness will matter in both nested requests. For a closed graph t, the [membership equivalence](../formal/FrontierResearch/IteratorSection/Core.lean) follows by applying π and η in the two directions.

    e t passes U    iff    core(t) passes M.

At t = h(b,j,p) from [C100](carrier-amplification.md#the-exact-request) this computation gives

    core(t)[A] k = k[b] (λx.π(j x)[A] k) p.

### Passing the actual two-tag test

The [result](../formal/FrontierResearch/IteratorSection/Union.lean) concerns the exact graph query(e,b,c) defined in C100. The labels b,c need only be legal. Neither distinctness nor nonempty menus are required.

Abbreviate by V the union of the predicates at c, restricted to closed graphs. If Q at b agrees with V on closed graphs, the inner request for x ∈ Q passes H(U) by choosing any predicate at c containing x. The first map there returns bottom and the payload copies x. By typing its encoding passes U. Thus the outer request passes H(U) by using Q and the echo at c. This direction works for **any** typed e:H(U)→U under that menu.

For the converse suppose no Q works. At O take the recording iterator k[t] f p = record(t,f,⊥,p) and abbreviate

    J x = k[c] ⊥ (copy x).

Use the unrestricted answer predicate at O to forbid J x for every closed x outside V and also the whole record k[b] J (echo c). Bottom is no record. The [calculation](../formal/FrontierResearch/IteratorSection/Record.lean) identifies the first map supplied by the core in this outer test with J on every closed input. Use πη on the encoded inner request and π ⊥ = ⊥ on its first map.

The recording iterator passes. Indeed, making a forbidden inner record would force the copy at c to pass. Applying this reader at O on bottom puts x into V. Making the forbidden outer record would instead use a single Q at b. Its first map J would force all closed members of Q into V, and the echo forces the reverse inclusion. Equality of records recovers the exact tag and both inputs even if b = c. Both alternatives are impossible. Yet the actual core returns the forbidden outer record, contradicting its passage at M. Together the two directions establish precisely the C100 union observation.

### A different choice for each answer

Choose b wide for e,π of width greater than one. At b allow just bottom with the code of O, or bottom with the code of I. Allow all candidates elsewhere. For i = O,I let zᵢ[A] k be greatest at A = i and bottom otherwise. The actual graph tests for the key of i, which is a finite positive observation. The bottom-only answer and bottom handler at i refute zᵢ at M. Hence η zᵢ fails U by applying π.

Take p = ⊥. Dispatch j on codes, with j ⊥ = ⊥ and j(code i) = η zᵢ. Neither allowed candidate supports this first map into U. Nevertheless the encoded request passes U. To test the core on any fixed A,k, choose i different from A. The observed first map sends both permitted inputs to bottom by strictness and the section equation. The bottom payload passes. Thus k may be applied under this choice. [Alternatives.lean](../formal/FrontierResearch/IteratorSection/Alternatives.lean) also chooses b wider than all operands of any proposed decoder d. The exact request theorem at e,d now gives a contradiction. The decoder is quantified before b is chosen.

### Just one choice

The [second counterexample](../formal/FrontierResearch/IteratorSection/Single.lean) changes the proposed control to avoid relying on special behavior of Joint. At the **same b** permit only the bottom-only predicate. Elsewhere permit all candidates. Put

    z[A] k = code I   if k[b] ⊥ ⊥ contains ground,
             ⊥        otherwise.
    j x    = η z
    p      = ⊥.

The condition uses one positive token at the handler's least arguments. At O test with the predicate containing just bottom and greatest, and use the constant greatest handler. It passes but the result code I is neither member. Thus z fails M and η z fails U. Even at bottom j fails, so there is no choice.

On each particular core test the result nevertheless equals k[b] ⊥ ⊥. When the condition holds that result is greatest, which is preserved under enlarging the first argument by monotonicity. Otherwise the observed first map is constantly bottom by πη and graph η. Hence the result passes the chosen answer predicate. No variation between two permitted choices is needed.

### What survives

The common-witness test on **unrestricted first maps** is stronger than the two-tag union test, even for an encoder built from typed closed programs on the actual recovery and iteration carrier. The [control](../formal/FrontierResearch/IteratorSection/Controls.lean) preserves the exact Joint equations with its own constructor. This encoder is a different term. The Boolean iterator has a different input functor, so no section for M there is inferred. Both packages still pass the necessary binder conditions of C103. The next question is whether an arbitrary encoder can retain all observations of the first map while passing a fresh independent second map as well.
