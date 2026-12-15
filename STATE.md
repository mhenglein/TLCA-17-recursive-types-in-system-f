# Global Attack Board — TLCA 17

> **Exploration mode.** Use Lean through stdin or temporary files outside the repository to test ideas. Keep publication frozen and add no `.lean` or `.tex` files here. See [AGENTS.md](AGENTS.md). Keep this file <= 120 lines.

## Exact target
- **Problem:** [research/problem.md](research/problem.md) (Urzyczyn 1999). Can explicit System F uniformly define Mendler's positive recursive types `mu X. sigma` up to full open `beta-eta` conversion?
- **YES** requires a uniform compositional translation of types + `Fold`/`Unfold` (or Mendler recursor) satisfying all open `beta-eta` equations.
- **NO** requires a single strictly positive body `sigma` (e.g. `H`) with a **global** proof ruling out *all* System F representations (arbitrary finite types and closed terms).

## Current review

15 December 2026 · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117). The [cut proof](notes/global-column-cuts.md) and [independent reconstruction](notes/global-frontier-review.md) exclude a retraction of Z(S) into any finite S under the open βη interpretation. Z(X) = ∀A.(X→A)→A is positive by [Mendler’s rule](sources/mendler.md). The negative answer is an ordinary mathematical argument under review. [Focused Lean checks](notes/global-local-views.md) cover the local implications. Extracting both traversals with shared binding addresses from arbitrary programs remains a certification task. The reader P alone remains open. Keep exploration mode and existing claims in place.

## Global routes & load-bearing bottlenecks

1. **Route A (NO — Global semantic / parametricity / model obstruction):**
   - Bypass encoding-by-encoding trace exclusions (`C112-C152`). Construct a model/invariant of System F up to `beta-eta` (e.g. Reynolds/Bainbridge parametricity, PER/realizability models, Bohm-tree/extensionality or cardinality/complexity invariants) where every System F type fails the Mendler retract/recursor equation for a fixed positive body.
   - **Bottleneck:** Find a semantic invariant preserved by System F `beta-eta` conversion that separates *all* System F types simultaneously (not just Church/Joint/tower classes).
2. **Route B (YES — Uniform construction / non-standard carrier):**
   - Attempt to construct a genuine System F carrier + `Fold`/`Unfold` for the minimal test body (e.g. `H` or natural numbers with predecessor + open `beta-eta`), or test whether `C152` finite-type witnesses extend uniformly.
   - **Bottleneck:** Handle open-term `beta-eta` conversion (not just closed values) and supply a uniform predecessor/unfold without extra free variables.
3. **Route C (Clean-room strategist & computational falsification):**
   - Run automated search/falsification (`experiments/`) over small System F types/terms and finite semantic models to test candidate invariants *before* proving anything; periodically run clean-room strategists reading only `research/problem.md` + this board.
   - **Bottleneck:** Fast negative tests that kill weak invariants in minutes instead of after 20 micro-lemmas.

## Key established facts & killed canyons
- `Joint.N` carrier fails the full `P` law for any closed recursor ([C097](research/claims/C097.md)).
- Finite package towers over `M` cannot capture the depth test ([C151](research/claims/C151.md), [C152](research/claims/C152.md)).
- **Killed canyon (do not extend further without a global closure):** Incremental syntactic trace/price exclusions (`C112-C131`) ruled out narrow syntactic families (Church folds, simple readers) without touching arbitrary System F carriers. Also note 249 unimported `.lean` files exist in `formal/` — do not add more.

## Archive
- Full historical claim log (283 lines): [notes/2026-12-14-state-archive.md](notes/2026-12-14-state-archive.md)
- Registry index: [research/INDEX.md](research/INDEX.md)
