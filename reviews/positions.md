# Review of the single-type case obstruction

13 December 2026 · [issue 28](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/28) · [formal revision e3c6ee2](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e3c6ee2941eed9bdfd6a100951d48855a9390ff4)

## Mathematical reader

A fresh reader read the [original problem](https://tlca.di.unito.it/opltlca/problem17.pdf) and then only the [paper](../paper/one-test.tex), without opening Lean or source notes. The reader recovered the two policies, the unchanged interpretation of a body, nonemptiness at the greatest input, finite rows at the body, reflection by pairs of lists and the contradiction on the orbit. No counterexample or mathematical dissent. The result covers the specified grammar, leaving arbitrary additional quantifiers open.

The reader asked for a clearer account of H as both a value and a tag, the typing argument, the total result case, counting at P, the one-way list criterion, the status of the probes and detection across P. Sections 23 and 24 now state these steps explicitly. The new bit relation is called Q to keep it distinct from a type variable. The reader saw manuscript SHA-256 `e7a6682a7ef2454b94202ddc7e0bc0a1373a5cd0b185ac2b924bb02fc1ede0ee`. The integrator checked the revisions and rendered pages at `14564b6975749fa24a21405af7957923c2f48f778caa11e21eaf26756e79df75`. No changes to the formal proof.

## Definitions and source reader

A separate static review covered the problem, the [1987 rule](../sources/mendler.md), its [specialization](../sources/stream.md), the [five new modules](../formal/FrontierResearch/Positions) and the [three exports](../formal/FrontierResearch.lean). The reviewer confirmed unrestricted instantiation, the grammar and final variable test, both policies, closure and reflection for two independently chosen lists, the orbit contradiction and the Church specialization. The default tag collapses every compound type, with its full candidate still available. Soundness suffices. The proof does not assume that equal model values give equal terms.

The separate controls use different selectors. Both equations can also hold for different input and output types as shown by [C021](../research/claims/C021.md). The reviewer stressed these boundaries. The obstruction concerns a single type N on both sides and one fixed result type E. The link from the 1987 rule is an ordinary derivation. The 1999 clauses, existence at arbitrary N and priority are outside these checks.

[Verification](../results/positions.md) · [Statement](../research/claims/C022.md)
