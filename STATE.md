# TLCA 17 · Recursive types in System F

**Negative answer under the [working interpretation](research/problem.md).** A definition preserving the System F fragment would have to provide the open Mendler law for the positive body `Z(X) = ∀A.(X → A) → A`. The [paper](output/pdf/word-transfer.pdf) and [Lean proof](proof/Printed.lean#L9-L27) exclude every finite carrier for this one body. A finite common context of extra parameters is allowed.

## Result and evidence

* [C154](research/claims/C154.md) proves word transfer from the two map typings and raw open βη conversion. The greatest word of S acquires a further letter in Z(S), so a variable of type Z(S) cannot be recovered through S. The step using the map X→S would recover it. The unfold rule would require the same recovery directly.
* [C155](research/claims/C155.md) excludes closed recovery for H, F, N and D at every closed carrier. The [four-page guide](output/pdf/current-results.pdf) relates this to the earlier package bounds, controls and tests for the full equation.
* [Original sources and limits](sources/word-transfer.md) · [Checks](results/word-transfer.md) · [Independent readings](reviews/word-transfer.md) · [Supplement](results/owned-child.md). Use `python3.12 -B proof/verify.py --guide` with Lean 4.33.1. The two audits name 85 and 14 exact lists of axiom dependencies.
* [#107](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107) records integration. [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) tracks the obstruction. [#120](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/120) tracks the applications. The [integration inventory](reviews/parallel-integration.md) distinguishes main, draft and independent work. Check issue ownership before changing a path.

## Boundaries and remaining questions

* A body with two domain crossings is positive under [Mendler's rule](sources/mendler.md). Strict positivity is a narrower restriction. The full law at `P(X) = ∀B.B → X` alone remains open here. [#118](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/118) concerns the construction side. H itself also has two crossings.
* [C048](research/claims/C048.md) gives actual reader recovery. [C097](research/claims/C097.md) excludes full recursion on one type that supports recovery and iteration. A solution for the reader alone would leave the Z obstruction intact.
* Translations changing ordinary System F or using extra definitional equalities are outside the statement. No novelty or external review claim is made.

## Review edition

[Review preparation](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/122) preserves the [proof snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/bdb251766ab4a71aa7d56cfa333c0a3d9fdc09c3/proof). [Simplification](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/121) and the [reader question](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/118) are separate follow-ups. The [conditional packet](experiments/trace-replay-117/README.md) dates from 15 December 2026. Its original seven-page article assumes a trace condition. The direct proof does not.

## Earlier approaches and limits

* [C151](research/claims/C151.md) excluded finite package towers. [C152](research/claims/C152.md) and [C153](research/claims/C153.md) show why the observation tests alone did not suffice. Their individual typed recovery gaps are covered by C155.
* [The cut argument](notes/global-column-cuts.md), [reconstruction](notes/global-frontier-review.md), [local typing](notes/global-local-views.md) and [parity proof](notes/global-parity.md) led to the direct argument. [The historical packet](experiments/trace-replay-117/README.md) asks for stronger trace data. C154 needs no such premise.
* **Killed canyons.** Restricted trace exclusions C112–C131 alone never covered arbitrary carriers. A count of demands, a fresh number on copying or a new edge inside every private type fails to track written positions. See the [objections and controls](reviews/word-transfer.md).
* [Earlier attack board](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/617c67e800704125c845f316d2b8be34db127f7c/STATE.md) · [14 December history](notes/2026-12-14-state-archive.md) · [Registry](research/INDEX.md) · [Publication and proof rules](AGENTS.md). The [120-line board limit](research/limits.json) is independent of the [lifted freeze](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107#issuecomment-7749023409).
