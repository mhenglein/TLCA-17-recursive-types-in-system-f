# Verification of four type tags

13 December 2026 · [issue 41](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/41) · [C034](../research/claims/C034.md) · [review](../reviews/finite.md)

At [2b3a306](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2b3a30611c96e5840511b4677df662570c178585), a fresh `git clone --no-local` passed `LEAN_NUM_THREADS=2 ./formal/check.sh`. Lean 4.33.1 checked all 140 audited declarations, kernel replay, and fresh replay of the root and all imports. Git reported a clean tree afterwards. The exact inventories use Lean's standard axioms as follows.

| New export | Axioms |
| --- | --- |
| `finite_collision` | propext |
| `finite_replies` | propext, Quot.sound |
| `finite_transport`, `finite_typing`, `finite_spare`, `finite_exclusion`, `finite_relay` | propext, Classical.choice, Quot.sound |

- [Conversion](../formal/FrontierResearch/Finite/Conversion.lean) needs rigidity, [typing](../formal/FrontierResearch/Finite/Typing.lean) needs permission at N and its other tag. The proof discharges both in [Exclusion](../formal/FrontierResearch/Finite/Exclusion.lean). The input syntax permits arbitrary well-scoped type applications.
- [Count](../formal/FrontierResearch/Finite/Count.lean) chooses one unused answer per family. [Handler](../formal/FrontierResearch/Finite/Handler.lean) supplies each required answer. No program is inferred from the semantic handler.
- The exclusion quantifies over all natural d. The inhabited control at d=1 identifies the carrier of [Theorem 29](../research/claims/C033.md) by definitional equality in Lean. The collision control checks that the tag transformation can fail at a different closed carrier. Neither control is used as a completeness argument.

| File | SHA-256 |
| --- | --- |
| [Public declarations](../formal/FrontierResearch.lean) | `420d6509e825e3095b0a40e9f54dee21334e4f81637164dcbbd40092a25b263d` |
| [Audit](../formal/audit.json) | `8e59e20bdeef0245584b9fbbeef6971d7f657c79141b919f61783c44c59ec289` |
| [Editable LaTeX](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9cdb67f3dc7033e2d40e4f37ff0eefdd93f40727/paper/one-test.tex) | `e65002f470f56f4457fd26097a21f3095e18d865788e31477aa390f16ca5fdfc` |
| [Working paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9cdb67f3dc7033e2d40e4f37ff0eefdd93f40727/output/pdf/one-test.pdf#page=52) | `fbc6055d80509e925b47d752a515221b121f1690e260bb9e69bd5a7349b2e6ea` |

## Paper and scope

The self-contained LaTeX file includes its references. No other project inputs are required. Tectonic 0.17.0 with a 120-second limit and its standard resources reproduced the 55-page PDF exactly from the source alone with the [published command](../README.md#build-the-working-paper). Checked the rendering of pages 1 and 50–55. The 259 current file links resolve, the 25 new Lean references point to declarations in the linked files and the 10 other targets are unchanged from [the verified previous edition](joins.md).

[Issue 41](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/41) records the source, combined checks and public GitHub readback by revision. No experiments are needed for the proof. The earlier β-only result, the scope of the βη question, the latest prior-work comparison and the limits of this proof are [separate from the kernel checks](../sources/finite.md).
