# Case analysis with an abstract child

13 December 2026 · [issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) · [Theorem 35](../output/pdf/one-test.pdf#page=76)

[TLCA 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about the recursive rules of [Mendler 1987, Figure 3.1](mendler.md). [Spławski and Urzyczyn 1999, §2.5](icfp99.md) present a step with a map back to the carrier and a recursive call. At the positive operator G(X) = ∀A.A→(X→A)→A the map back alone suffices to derive the two open case equations. See the [explicit specialization and references](stream.md). The word reader tested here is an attempted implementation of the simpler case requirement. The package J, reader type Q and restrictions on the successor come from this attempt.

## The open equation

Abadi, Cardelli and Plotkin, [Types for the Scott numerals](https://lucacardelli.name/Papers/Notes/scott2.pdf#page=2), 18 February 1993, pp. 1–2, distinguish an isomorphism from βη cancellation in the proposed System F construction. Jenkins, [Elaborating inductive definitions in Curry-style polymorphic type theory](https://cwjnkins.github.io/assets/Je20-Comp.pdf#page=13), 14 May 2020, §4.1.2, printed pp. 12–13, discusses both reductions returning the given base or using the original predecessor. The [source record](stream.md) gives checksums and the comparison to these passages.

Here the case equations are at the single result E. At the specified N the two-law proof uses the zero law to force a nonempty value at the empty child. Fixing every numeral does not imply conversion at a free child. The calculation with N(U) and N(V) uses both η rules and preserves the change of type. [C021](../research/claims/C021.md) then gives an embedding with two different types, insufficient for its same-type instance.

I checked the original entry again and searched for System F, Scott numerals, open case analysis, recursive types and recent preprints. I found no verified solution for the full question. See the [discovery limits](README.md). This is a comparison of hypotheses. No claim of novelty.
