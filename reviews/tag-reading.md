# Review of the carrier bound · 13 December 2026

An independent reader reconstructed the argument from the ordinary note at 9b5a3e9 and then checked the Lean path through small, needs, privateToken, fails, support, typing and conversion. They confirmed that the small set omits at least one tag. Domain arguments pass after shrinking because their quantifiers are positive relative to the domain. In particular no semantic reflection into syntax is needed.

The reader stressed that environments must consist of values closed under entailment. The open input need not satisfy the full-world typing predicate for the conversion proof. The free type variables are assigned the singleton bottom candidate. The bound variables admit all candidates containing bottom, even when those candidates are not themselves closed under an additional operation.

The reader requested the exact polarity convention and explicit tag count. The four-page paper now defines polarity by the number of arrow domains and counts one outer tag plus one for each spine quantifier. The formal statement uses every small list of indices together with bottom. The finite-world description in the note is a special case of the same argument.

They identified the type (I → A) → A as outside the result. A separate semantic example now tests the failure of the generalization. No reviewer endorsed a claim of full non-definability.

## Counterexample review

At 50ea8d0 the reader independently checked evaluation at the probe, observation with the private tag and bottom, and the singleton candidate. The example refutes the zero-tag bound at a carrier with zero spine quantifiers. It leaves open a different finite bound or a lemma restricted to denotations actually produced by the proposed maps.
