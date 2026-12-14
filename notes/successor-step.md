# Can the full step distinguish a value from all its finite fragments?

14 December 2026 · 17-ARBITRARY · A132 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7710150199) · base 0ecafd43ff2e2d15a0127ec52a8d49ad376c56a9

## Route before implementation

Return to H(T) = ∀Y.(∀X.(X→T)→(X→Y)→P(X)→Y)→Y from C100, with P(X)=∀B.B→X. Work with any closed T and typed open split e,d of H(T) into T. This is necessary for its own full law. Reconstruct the two arguments of the step for P from that split as in C059. Use sets of C117 term tokens at zero cost, rather than the graph record of C099. A candidate is a downward closed collection of sets, containing the empty set. Use ordinary function preservation on whole arguments, and at a universal test every permitted pair of label set and candidate. Every candidate with empty label set is allowed, so compound type instantiation is unrestricted.

Fix one nonempty label set M. Consider

    h[Y] g = g[M] id (λx.(d x)[Y] g) ∅
    v      = e h.

Here M is supplied as the label set at a free semantic type, with raw identity at that variable. No typing assertion about h at M is made before checking the interpretation. Use a baseline menu with all candidates at M. For a second menu, allow at M only candidates admitting v or admitting a singleton trial {leaf i} for some i. The definition of v uses no menu. For the ordinary T test every singleton trial should fail, by following empty slots at the leaf and selecting the least candidate under the empty label set.

At the baseline, h should pass H(T) by instantiating the opposing step at the actual carrier candidate. At the second menu consider as answer the sets missing at least one leaf. Test the step with a semantic function guarded by M. It emits leaf 0. For i≥0 emit leaf (i+1) if the first map sends the singleton trial i to a set containing leaf i and the second map on v contains leaf i. The payload is ignored. These are finite demands on the functions, since application at v uses a finite bag. If the hidden candidate contains v, the second map cannot supply all leaves. If it contains a trial, the first map must fail on that trial. The step therefore passes. But on (d v) the open split makes the answer reproduce itself on the right, and the first map is identity. Induction would force every leaf, so v must fail T.

For finite values, application only inspects finitely many demand bags. Downward closure should reduce each arrow test to finite arguments drawn from those bags. A universal at M applied to a finite set should be insensitive to adding an unused singleton trial to any candidate. Check this under nested arrows and quantifiers by tracking the finite set of tokens read at a free variable. Thus **all finite fragments of the very same v should pass** T in the second test, and the two menus should agree on all finite values at every type. Check the exact interpretation of arbitrary substitutions, the typing of the semantic step, the two actual recovery splits on their own bodies and the effect of dropping the first map. Compare with the C109 limit argument. If the discontinuity is genuine, locate where a hypothesis about the whole value can first enter a finite type.

## Result

Lean verifies the plan for the actual encoded value at every proposed split. It passes the baseline. It fails the filtered test. Every finite subset passes the filtered test. At **one** negative universal the choice needs every trial and at least one piece of the encoded value. The piece need not be infinite in this proof.

### Why the input is legitimate

Use [sets of term tokens](../formal/FrontierResearch/SuccessorStep/Values.lean) on the forest of C120. At a term or type slot, application to a set x returns z just when the function contains the token with some finite demand bag drawn from x and result z. At trivial cost both β equations and open conversion are inherited from C117. In particular d(e x)=x on every set x by substitution into the open equation. The [arrow test](../formal/FrontierResearch/SuccessorStep/Typing.lean) quantifies over sets in the domain candidate. A universal quantifies over permitted label sets and candidates together. Use the assigned label set at a type variable and the empty label set at any compound instantiation. The latter allows every candidate, including the actual interpretation of every compound. Weakening and substitution justify the typing induction.

Take M={1}, the only permitted nonempty label set. Write ℓᵢ for the token with head i and both slot numbers zero. Its two empty demands have itself as result. No set admitted by a closed type can contain ℓᵢ. Apply to empty arguments along the result path and choose the least candidate at the empty label set for every universal. At the final variable the token is forbidden.

The [input](../formal/FrontierResearch/SuccessorStep/Input.lean) uses the raw value of d. In any policy allowing the interpretation of T at M, instantiate g at that candidate. The identity and callback pass by direct evaluation using typing of d. The empty payload passes every reader test. Hence h passes H(T) and v=e h passes T in the baseline. This checks the raw value without assuming typability of the expression h at a fresh variable.

### Why the same value fails

Use the [successor step](../formal/FrontierResearch/SuccessorStep/Step.lean) of the plan. The answer candidate Y consists of sets missing some ℓᵢ. A call at a label set without 1 returns nothing. At M the exact output is

    {ℓ₀} ∪ {ℓᵢ₊₁ | ℓᵢ ∈ j({ℓᵢ}) and ℓᵢ ∈ u(v)}.

The step contains one token for each pair of supporting bags with empty demand on the payload. For X admitting v, a valid u:X→Y makes the second test fail at some i. For X admitting {ℓᵢ}, a valid j:X→T makes the first test fail at that i. Thus the step passes. If v passed T, typing would make d v pass H(T). At empty answer label set and this step, d v=h gives an element o of Y. Its first map is identity and u(v)=o. Starting with ℓ₀ the output contains every ℓᵢ by induction, a contradiction. No token has an infinite demand or circular definition.

### Where the choice is made

[Descent](../formal/FrontierResearch/SuccessorStep/Descent.lean) trims a failing arrow argument to the tokens occurring in demand bags of the current function. This preserves application and can only help membership in a domain. Follow either the reversed domain failure on that argument or the result failure on the application. At a positive universal the filtered witness is also permitted in the baseline. At a negative universal take a baseline witness of failure. If its body passes under the filtered policy at this candidate, descend again. Otherwise the label set must be M, and the filtered body passes at every candidate still permitted there.

This is the [single site](../formal/FrontierResearch/SuccessorStep/Site.lean). Fix its subvalue f, outer environment σ and rejected candidate C. Within the filtered policy enlarge C by all subsets of one trial. The body passes, so comparison must find a positive occurrence of the bound variable observing a newly admitted set. This can only be the trial itself. Do this at the same site for every i. Enlarging by all subsets of v instead gives a subset y of v outside C, necessarily nonempty. Paths below the site may vary. Reachability retains actual projections, applications and subsets of demands but forgets the outer assignments along the path.

[Agreement](../formal/FrontierResearch/SuccessorStep/Fragments.lean) holds even for an infinite set if some ℓᵢ is absent at all variable occurrences reached by decomposing its tokens along the tested type. Such a set cannot reach the site starting in either direction. Every finite set misses some ℓᵢ by induction on the type taking finite maxima over each bag. This proves agreement for arbitrary identical assignments on free variables and every parameter v. Apply downward closure at the baseline to each finite piece of v.

### Falsification and controls

The [small example](../formal/FrontierResearch/SuccessorStep/Boundary.lean) uses ∀A.(∀X.(X→A)→A)→A. Write [x]y for a term slot demanding x and returning y, and ρ for a type slot. Use tokens

    fᵢ = [zᵢ]ℓ₀
    gᵢ = ρ{1} [fᵢ]ℓᵢ₊₁
    hᵢ = ρ∅   [gᵢ]ℓᵢ₊₁
    zᵢ₊₁ = ℓᵢ,    z₀ = h₁.

This is well founded since h₁ uses only z₁=ℓ₀. For v={hᵢ}, the baseline can choose X least and supply the entire function {fᵢ}. In the filtered policy take A forbidding ℓ₀ and requiring some absent successor. The argument {gᵢ} is legal. A candidate containing v contains {z₀}, and one containing a trial contains some {zᵢ₊₁}. Thus a typed function must lack the corresponding fᵢ. But applying v to this argument returns every successor. The same verdicts and reachability hold with the filter parameter equal to the value tested. This supplies no encoder or decoder.

[Removing the first map](../formal/FrontierResearch/SuccessorStep/Results.lean) by existentially dropping its demands makes this particular step invalid for iteration. Choose X containing just the subsets of the zeroth trial. The nonempty v contains a token outside that trial. A callback triggered by this token alone can produce every leaf on v and nothing on X. The original Joint and Binary splits give exact identities on all sets at their own types and their iteration conversions remain valid.

[C109](limit-choices.md) used the full law to obtain a failure at the union of relaxed inputs. It also supplies reductions from the carrier predicate. Here a split alone suffices and the variation is in the candidates permitted at M. There is no general exclusion yet. Can an actual payload force the observation y inside this binder to be infinite by requiring C to admit all finite subsets of v?
