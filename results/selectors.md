# Verification of the finite selector theorem and combined proof

13 December 2026 · [C045](../research/claims/C045.md) · [review](../reviews/finite-selectors.md) · [issue 57](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/57)

[Public base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/a3704a0b69d6427080c7dc19da27f867f9526294) · [submitted selectors](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/aeb450b048cda04c93fee6cfa046313eb4097e5f) · [submitted word tests](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/58ca146c276f8ede4ba3653db2493dbc70926feb) · [combined proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22fcaa9f167f2e02fa0300b1884f991b721cdff5)

## Proof and controls

The [eleven-module record](finite-selectors/verification.md) includes the worker's exact statements, source hashes, controls and axiom lists. I read back the signed coverage, negative-binder check, typing and conversion dependencies. The [exclusion](../formal/FrontierResearch/FiniteSelectors/Law.lean) supplies all type instances before and after the guard. In particular, choosing a list at each D does not restrict what programs can instantiate. [Carrier](../formal/FrontierResearch/FiniteSelectors/Carrier.lean) and [Programs](../formal/FrontierResearch/FiniteSelectors/Programs.lean) work for arbitrary lists, including the empty list. [Boundary](../formal/FrontierResearch/FiniteSelectors/Boundary.lean) checks the first and last ternary projections, failure of unrestricted unions, a token lost by visible keys alone and the exact interaction of zero with three.

## Combined Lean check

```sh
LEAN_NUM_THREADS=1 ./formal/check.sh
```

PASS on the [combined proof revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/22fcaa9f167f2e02fa0300b1884f991b721cdff5) in an isolated clean checkout with Lean 4.33.1. I compared the prior proof sources with [the checked dependency revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/efd5e5345df4992741efbff814768cfe95a063bf) and reused a private copy of its unchanged build products. The new modules and root were built in the isolated tree. The ordinary kernel check and a fresh replay of the root and all imports passed. The checker reported 241 audited declarations. The separate public workflows and clean source reproduction are recorded on the two issues. A repository reproduction that reports Lean as NOT_RUN is separate from the command above.

The root exposes five new declarations starting with `direct_` and thirteen with `selectors_`. Of these eighteen, `selectors_recovery` and `selectors_signs` use exactly `propext` and `Quot.sound`. Each of the other sixteen uses exactly `propext`, `Classical.choice` and `Quot.sound`. No new axioms or dependencies were introduced. See [declarations](../formal/FrontierResearch.lean), [readback](../formal/AxiomAudit.lean) and [inventory](../formal/audit.json). The initial wrapper for recovery lacked the namespace of `MixedSelectors.Recovers`. Qualifying it resolved the elaboration failure before the check.

[The article and the word result](direct.md) give the limits of the mathematical claims.
