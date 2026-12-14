# Can a captured identity survive all the earlier tests?

14 December 2026 · 17-ARBITRARY · A118 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7701878356) · base c61d204519aad3749d1c9304908db9ff040287a0

## Route before implementation

Challenge [C113](../research/claims/C113.md) at its strongest point. Use the actual experiment, the same open intervention, the same encoded probes and the same fixed arguments at **all** levels, without replacing the observation by a direct remote read. Try to reproduce the exact contrast using a single fixed genuinely typed split H(B) ≤ T. There should be one difference from the desired split, namely B ≠ T. If successful, the example would defeat any argument from the open equation alone. It should also tell us where to use the equality of the types.

Take O = ∀Z.Z, I = O→O, B = H(O), Y = ∀Z.(B→I→Z)→Z, T = H(Y). Here H(U) = ∀A.(∀X.(X→U)→(X→A)→P(X)→A)→A. Write c z for the Church pair of z:B and identity at O. Use two left inverses p:Y→B. One simply takes the first projection. The other returns

    p y[A] h = (fst y)[A] (ΛX.λj r q. h[X] (λx.(snd y)(j x)) r q).

The open equation p(c z) = z contracts by the two usual η laws. Map c and p through H, by postcomposing the first map supplied to a handler. These are the encoder and the two decoders. Verify both split equations and their typings. The second decoder can capture an earlier identity as part of a closure even when it acts like the first one in the absence of an intervention.

### Test the whole sequence

Use the notation of C113. In formulas below write Mᵣ(U) for the masked value at depth r, which is bottom where i+mr < N and otherwise uses Eᵣ(U). Write Lᵣ for the simpler operation that drops the same levels without altering the others. This is at full height, with all original level numbers. Restrict first to m ≥ 1. Prove the following reductions or find a failed equality.

* Masking a universal commutes with application to a tag. A masked arrow masks its input one depth deeper and its result at the current depth. In particular Mᵣ(O) = Lᵣ.
* Apply the first and second projections to M₂(Y)(c z). The first should give L₂(M₄(B) z), the second the similarly masked identity which acts as L₂. These are equalities of rows. By comparison the projections on L₂(c z) give L₂ z and identity restricted by L₂.
* At the first adjacent observation from N to N−1, the encoder maps the given constant first map by c. The handler inside M₀(T) returns the chosen inverse applied to M₂(Y) of this pair on that constant value. When using the second decoder, the result at N−1 can run the next experiment as M₄(B) on the original encoded top, with L₂ still wrapped around the first map. At the next adjacent observation watch the changed type. A first map in B returns O, so here its mask only cuts off the earlier levels. The projection still has the original L₂ available on this map. Check whether the new result has the same form with L₂ alone on the pair, losing its M₄ part. At subsequent observations try to propagate this expression until reaching the first inactive level. Verify that a bottom output yields bottom at all remaining tests.
* With the first decoder there is no captured map. After the initial M₄(B) the next test should simply give the unaltered encoded value, so the rest should return code 1. Check the height and width boundaries, including width zero.

The graph zᵢ supplied as a result of the prescribed first map is produced by the actual encoder. It need not denote a term of type B. This is also a raw experiment in C113. All uses of equality at the top alone must be justified. Earlier input coordinates there are those of the original encoded row, and the experiment is allowed to continue at an arbitrary replacement. Determine whether enforcing actual typing of the intermediate assignments would prevent this example while retaining the necessary direction of C113.

## Result

The proposed example works. [C114](../research/claims/C114.md) gives two different answers with the very same encoder. Use the actual decoder experiment from [C113](erased-arguments.md#the-experiment-independently-of-any-plans) at positive height N and width m. The two decoders receive exactly the same carrier values, both before and after insertion.

| Observation | Decoder using the stored identity | Decoder using only the first projection |
| --- | --- | --- |
| Without insertion | code 1 | code 1 |
| Width zero | bottom | bottom |
| Positive width, N ≤ 2m | code 1 | code 1 |
| Positive width, N > 2m | bottom | code 1 |

The arrow-domain depth of T is seven. Thus the first decoder gives exactly the contrast required of a hypothetical split in C113 throughout its range N > 7m. The type mismatch B ≠ T is crucial. This example does **not** solve the recursive type problem.

### Why it works

[The pair](../formal/FrontierResearch/CapturedIdentity/Pair.lean) lives in the ordinary explicit calculus. There is no free selector, special constant or raw oracle in either program. Both inverse equations hold on an open variable, by reduction and η. The semantic arguments used by the experiment, in particular the replacement supplied to the previous decoder, need not be denoted by typed terms.

The [actual test](../formal/FrontierResearch/CapturedIdentity/Result.lean) uses the full row of the encoder output as in C113. In calculating a replacement, the specific decoder uses its input at the current level as a function, applied to the type tag and a handler. Consequently [its top response](../formal/FrontierResearch/CapturedIdentity/Observation.lean) depends on just that top graph. This is a property of these programs, not a general statement about arbitrary decoders.

Write zᵢ for the top of the encoder at height i, with the original starting graph at zero. Use xᵢ for the row with just zᵢ at i. In the equations that follow, i is the height **after** one application of the decoder, lower handler and its fixed arguments. Use Eᵣ for the open C113 term with its original parameters. Mᵣ(U) applies Eᵣ(U) and drops levels j with j+mr < N. Lᵣ merely drops those levels. Applying a masked function at U→V masks its argument with Mᵣ₊₁(U) and then masks the result with Mᵣ(V). Type applications carry the same index r.

At the first observation, width zero immediately drops the handler. For m ≥ 1, the [handler computation](../formal/FrontierResearch/CapturedIdentity/Handler.lean) gives the top at i=N−1 of

    p (M₂(Y) (c xᵢ)).

By [projecting this pair](../formal/FrontierResearch/CapturedIdentity/Projections.lean), the first part is L₂(M₄(B) xᵢ). The second part is L₂ of the identity function. Applied to any argument, it returns L₂ of that argument. The first projection alone leaves a mask on B. At its next first map the codomain is O. Masking O just drops a prefix of the row. For m ≥ 1 the new top is retained and the first projection has no use for the earlier components of that pair. This recovers zᵢ₋₁. All remaining observations therefore return the original data, ending in code 1. The separate case i=0 uses the starting graph directly.

With the second projection in play, [the next result](../formal/FrontierResearch/CapturedIdentity/Relay.lean), when i ≥ 1, is instead the top at j=i−1 of

    p (L₂ (c xⱼ)).

This equation continues, with j decreased by one, whenever the previous top was retained by L₂. The identity read from that pair acts as the very same L₂. Thus even when the next request itself crosses just one level, the cutoff remains the one installed at the original height. When j+2m < N, this value has bottom at its top. Bottom propagates through all remaining tests. Otherwise, if every level down to zero is retained, the answer at zero is code 1. [Compare](../formal/FrontierResearch/CapturedIdentity/Compare.lean) checks both sides of the boundary and the endpoint independently.

### Implication

A proof that only uses the open composite, the finite height of the type tree and the pattern of the raw applications would allow this example. There is a concrete point at which the missing hypothesis could matter. At the next observation the first map supplied in the experiment returns another encoding, from the same fixed encoder whose target is T. The term acting on it here was constructed for a first map into B. C113 can justify the needed membership by induction at one and the same type.

Another test is to change what is supplied at the deleted coordinates. In this example a fresh pair of bottom and identity is available there. Can the transfer between plans accept such a replacement while restoring the exact outcome of the experiment? Does any proposed representation have to resist **all** replacements allowed by its argument types?
