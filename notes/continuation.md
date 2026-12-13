# A030 · Observing the argument of a continuation

13 December 2026 · 17-AD · [issue 30](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/30) · main b1f5b4452d120758e1200396f66f7636f162e03f · codex/tlca-17-continuation

## Exact input

Let M = ∀B.S(B) where S is built from B and arrows. Take N = ∀A.(M→A)→A. Can the closed programs of [C021](../research/claims/C021.md) at M=N in that claim satisfy both open equations? The M used here is the inner argument type. The case operations must all use the same N. The Church numeral type for the inner M lies outside [C023](../research/claims/C023.md). There are infinitely many distinguishable rows on that M. No bound on either program syntax or instantiation.

## Proposed proof

Take the [binary test](../formal/FrontierResearch/Markers/Shape.lean) with default tag 0 supporting every candidate containing bottom and private tag 1 supporting Q, agreement of emptiness. Let H be greatest and I the raw identity. Use brackets for application to a tag. Set v₀ = ⊥, wᵢ = s vᵢ and vᵢ₊₁ the value that returns wᵢ[1] at 1 and ⊥ at 0. The token guard is a closed value of the raw model. Each vᵢ passes against itself under every admissible test on these two tags, including tests in more coordinates. Any two stages agree at the default tag.

1. Show w₀[t] H nonempty for t = 0,1. Both case laws give s ⊥ nonempty. Use asymmetric binary typing with H and t as the two tag values, Q as candidate, and H on both sides as continuation. Greatest arguments detect nonemptiness. By monotonicity the answer is nonempty at every later stage.
2. Record mᵢₜ = wᵢ[t] I. For fixed t, all mᵢₜ[0] agree. Use the existing six-place typing test with only the first three coordinates relevant. At 0 allow every candidate. At 1 allow the condition a = ⊥ or b[0] = c[0]. The inputs ⊥,vᵢ,vⱼ pass. Test their successors at t with this same condition and H,I,I. The callbacks are related since the M argument at 0 can be tested with equality in the five protected coordinates. This forces equality after the tag by induction on the simple S. The first coordinate of the answer is nonempty.
3. Recover the behavior on an arbitrary closed model callback k. At 1 allow protected equality and the condition a = ⊥ or there exists a closed u with b = k u and u[0],u[1] agreeing exactly with c[0],c[1]. At 0 keep all candidates. Test the diagonal of wᵢ at t with this condition and H,k,I. Protected equality at each inner tag makes the callbacks related. This forces wᵢ[t] k = k u for a u sharing both observations with mᵢₜ. The witness can depend on k.
4. Each mᵢₜ passes M against itself in the initial binary test. Add the binary relation at M as an extra candidate and apply to I. The M test can only shrink because the matrix is simple. At the private tag S has finitely many rows by the arrow count. Choose i<j with the same private row at each t. The identical default observations and self-tests give related mᵢₜ,mⱼₜ. Step 3 then gives related wᵢ,wⱼ, covering every default candidate as well.
5. A failed private observation of the predecessors is reflected through the two semantic probes and h as in [the earlier proof](../formal/FrontierResearch/Markers/Reflect.lean). At every descent we need the unmasked successors related. Check carefully whether the default responses can be recovered following descent. A repeated pair of private rows alone would not imply this without an additional argument.

## Critical tests

The identity observation need not be a raw left inverse of the continuation. Check that the two tag observations suffice in the tests of M. Self-relation of vᵢ is required for all auxiliary policies. Do not extend it to arbitrary masked values. A comparison including H must be justified even at 0. Test uses of k on invalid terms. Check a real closed inhabitant at the Church argument, failure of the earlier grammar, nonempty outputs at bottom and the separate laws. The case rule for two distinct types in [C021](../research/claims/C021.md) should remain possible.

## Repair before formalization

The last step has a real gap. Masking discards the default observation of a predecessor. At the outer N, the full test on M can shrink, so the default test on N can grow harder. A repeated pair only gives information about the masked predecessors.

Keep instead the ordinary orbit x₀ = ⊥, xᵢ₊₁ = s xᵢ. Call a value uniform at a type if it satisfies the diagonal tests for all two-tag policies in the proof, including the auxiliary six-place policies. Every xᵢ is uniform. For t = 0,1 put mᵢₜ = xᵢ₊₁[t] I. These values are uniform at M by adding each desired test on M itself as a candidate. For each mᵢₜ take a separate input vᵢₜ, with default value bottom and private response k mᵢₜ. These are uniform at N. The guard argument in step 2 works on any two such inputs. Steps 2-4 make it possible to force a collision of s vᵢₜ and s vⱼₜ in the full binary relation.

The case program reflects every pair of finite observations turning related N inputs into equal emptiness bits. Use a branch that ignores the input at P(O), and reports the observation at tag 1 of O. Observing vᵢₜ[1] at a callback detecting any one token of mᵢₜ[0] recovers equality of the two default results. Such a callback preserves M→Q since the default choice includes equality. Thus it suffices to force a repeat of six finite rows. For each t, compare the private S rows of mᵢₜ and those of (s vᵢₜ)[u] I for each u = 0,1. The ordinary successors are then related by step 3.

For descent on the ordinary orbit, reflect the Q tests of x[1] directly. To recover the default test compare x[0] I and y[0] I. Related inputs send I,I into related M values at 0 by taking M itself as the candidate. Arbitrary token tests at the inner default recover exact equality. Lists of arguments at the inner private tag recover the simple S relation. Thus, for ordinary positive stages, step 3 recovers the whole default relation as well. Bottom is separated at tag 1 by the nonempty response. No assumption of a second result type for h is needed.

## Simplification

Use vᵢₜ[1] = xᵢ₊₁[t] directly. Each candidate at 1 is also permitted at 0. Hence moving either slice to 1 and masking 0 preserves the diagonal tests without quantifying over all tests on mᵢₜ. Compare each xᵢ₊₁[t] on all pairs of callbacks M→Q. This information suffices to recover the default equality and the private simple test at mᵢₜ by the graph test in step 3. It suffices to count four rows, the private S rows for (s vᵢₜ)[u] I with t,u each 0 or 1. Recover the same observations of the original predecessors in the descent step by the open case law. A token observation can use the principal value for the arrow requesting that one token.

## Checked version

The simplification works. The [proof](../formal/FrontierResearch/Continuation/Bound.lean) counts only the four indicated rows, indexed by the two moves t and the two outputs u. Place each row in the finite list for S with the variable tested by Q. For two positive ordinary stages with the same four rows, first recover the full relation between the successors of their stored slices. Then use the open successor equation to recover the thin comparisons of the original two slices. The [observation lemma](../formal/FrontierResearch/Continuation/Observe.lean) upgrades these to the full relation on the identity samples. The [callback lemma](../formal/FrontierResearch/Continuation/Graph.lean) reassembles the full relation on the ordinary stages. Descent on those stages keeps the original sequence intact. The final comparison would equate an empty response with a nonempty one.

In the first stage of descent compare two ordinary successors of successors. In the last stage reflect the comparison of s ⊥ and s (s x) into a Q comparison of ⊥ and s x at tag 1 and the greatest callback. No self-test at an invalid callback and no inverse of s on arbitrary terms are used.

The [Church control](../formal/FrontierResearch/Continuation/Example.lean) checks the closed inhabitant ΛA.λk.k zero, failure of both earlier grammars and infinitely many rows for each of the full binary tests at M and N. The default comparison at M reads exact equality of the two results on tag 0. Applying both to the same shift and initial token distinguishes every two numeral indices. The tag-0 test at N can choose the entire test on M and use the identity callback. This detects the same differences at the outer type.

**Limit.** This proof uses the simple inner matrix to obtain exact comparisons after the inner tag, a monotonicity property when a candidate is added, and a finite family of private rows. Further quantifiers there require a new argument. It also uses the specific outer continuation type. A general closed position type need not have this form.
