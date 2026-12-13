# Verification of negative choices

13 December 2026 · [issue 48](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/48) · [C038](../research/claims/C038.md)

The first [semantic counterexample](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d54b6796c6104bd3a87975042d9268daf5e735f3) preceded the [extension](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9ab9bb573cb9503bed5710848ceddc6aeda2771d). The first scoped kernel invocation failed to find leanchecker on PATH. Running the pinned binary from Lean's bin directory passed. The final twelve NegChoices files and the affected array chain compiled with one thread through both control modules. The scoped replay passed for NegChoices.Control. The [note](../notes/negchoices.md) records the failed arguments and corrections.

The integrator compared the submitted files after merging and imported both sets of controls. The older public array declarations, including coverage of both previous grammars, still have the same statements. The internal comparison now takes two policies with a common alphabet. Read the new constructor in [Path](../formal/FrontierResearch/Arrays/Path.lean) when interpreting `arrays_exclusion` or `arrays_inhabited`.

| New public declarations | Exact Lean axioms |
| --- | --- |
| `negative_examples` | propext |
| `negative_raw` | propext, Quot.sound |
| `negative_comparison`, `negative_domains`, `negative_boundary`, `negative_concrete`, `negative_inhabited` | propext, Classical.choice, Quot.sound |

The [clean combined check](article.md) at [0c07e4f](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0c07e4f3ae0eb7d0a75dca3ca1e3aedead8d4fa6) passed with all 206 audits and fresh replay. See the [independent readings](../reviews/negchoices.md). No bounded search or definability assumption about the counterexample enters the proof.
