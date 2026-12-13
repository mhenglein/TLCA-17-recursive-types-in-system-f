# Which iterator is fixed?

13 December 2026 · [issue 35](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/35) · [Theorem 23](../output/pdf/one-test.pdf#page=32)

## Explicit System F

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) separates the positive result for induction, attributed to Geuvers and Spławski, from the question for recursive types. The distinction is visible in the [1987 source](mendler.md), §3.1.1, pp. 26-28, and the [checked 1999 copy](icfp99.md), pp. 4-5 in the paper's own numbering.

- Spławski and Urzyczyn, [Type Fixpoints: Iteration vs. Recursion](https://doi.org/10.1145/317636.317789), 1999, §2.4, Proposition 3. This is their λ2I representation, with the recursive call and the original shape supplied at an abstract type X. Their β computation is the source for the two programs at the start of Section 37. Proposition 2 is the other iterator, λ2J, which uses a lifting. The types and constructors differ.
- Section 2.5 of that paper gives λ2R the extra X→M map. Under its computation this map is the identity at M. A program typed for arbitrary X must already type-check before that specialization. The negative result here is about keeping the λ2I implementation while attempting to read the original value back. Nothing in the TLCA question requires using that particular implementation.
- Abel, Matthes and Uustalu, [§3.6, Lemma 1](https://www2.tcs.ifi.lmu.de/~abel/tcs04.pdf#page=27), preprint dated 27 March 2004. See [the comparison and file digest](tower.md). For the first-order instance, ordinary application is the iterator. Its computation and the raw inverse in [Hidden/Raw](../formal/FrontierResearch/Hidden/Raw.lean) have very different typing obligations. The extra requirement for G is derived from the original rule in [the Scott calculation](stream.md). It uses just one computation at result G(M).

- Andreas Abel and Ralph Matthes, [Fixed Points of Type Constructors and Primitive Recursion](https://www.cse.chalmers.se/~abela/csl04final.pdf#page=10), CSL 2004, §4 and §4.1, p. 10 of the author PDF. This is the paper that conjectures there is no reduction-preserving embedding of MRecω in Fω. It uses Curry-style terms, arbitrary kinds and additional connectives. Section 5, pp. 12-13, gives an embedding in Fixω, with recursive type equality. Theorem 2 on p. 13 is a normalization theorem. Neither is a decision about plain System F βη. SHA-256 `ce1d4042f831541d03d9dac219618f0df066750738771b05bd03f00c121f6861`.

## Other notions of equality and other languages

Denis Firsov, Richard Blair and Aaron Stump, [Efficient Mendler-Style Lambda-Encodings in Cedille](https://cshub.bc.edu/stumpaa/papers/itp-2018.pdf#page=11), ITP 2018, §5.1, author copy pp. 11-12. They distinguish the cancellation law foldHom for FixM from the use of induction on FixIndM. The latter has a proof algebra with an additional identity map. In outAlgM they lift this map and erase the coercion. Their lambek1 proof gives actual computation after erasure in Cedille. The calculus and the representation are different. One cannot supply an arbitrary System F step X→M just by writing the identity at X. [Section 37](../output/pdf/one-test.pdf#page=32) checks the tempting raw equation and the failed type judgment separately.

A [discussion on adequacy of Mendler numerals](https://cstheory.stackexchange.com/questions/48514/is-the-mendler-encoding-in-system-f-adequate) gives the same shape G. The answer uses parametricity to compare different choices of the hidden type. This is a lead on a related question about closed inhabitants. Theorem 23 tests the conversion of an open term. It applies a logical relation only to an assumed typed program. It never turns a parametric equality into a conversion.

## Search limits

On 13 December 2026 we checked variations of System F, Mendler encoding, predecessor, destructor, retraction, left inverse, recursive types, definitional equality, βη and recent work. The Cedille paper and the discussion were read through web-indexed text. The broader [citation and formal repository search](README.md) records independent limitations. No source checked here gave a full answer to the original question. No priority claim.
