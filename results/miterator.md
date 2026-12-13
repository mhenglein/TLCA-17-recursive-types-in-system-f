# Checks of the Mendler iterator result

13 December 2026 · [proof f42fefe](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f42fefef2555c80c64789f914a94700364d203e0) · [issue 25](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/25)

A clean `git clone --no-local` at the proof revision passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 58 exact axiom audits, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports passed. The checkout remained clean. The five new exports each use exactly propext, Classical.choice and Quot.sound.

| File at f42fefe | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `b8b0ff5a2a48006608cab419d58bd1c33112199b7091b0368d70e0e92ab53e34` |
| [Axiom inventory](../formal/audit.json) | `57dbfaf15e64023f4318308e62a92a9497ce6f60aa94d4ee01b18136f7042227` |

- `negative_step_bound` covers the recursively defined grammar. `mendler_iterator_bound` specializes it to a body positive in X.
- `mendler_iterator_control` checks the standard constructor and iterator at P, both open sides and their conversion. It also excludes every pair at this carrier and at the double-negation example.
- `inverse_image_limit` takes V = X with a total answer relation. The largest choice accepts the constant H response. The bottom-only choice rejects it.
- `step_direction_limit` takes ∀X.(X → A) → A. At tag 3 the two sides evaluate their arguments respectively on H and bottom. When X is total, the answer bits agree. At the additional bit test on X, two identity functions are related yet their answers differ. This refutes transfer in the opposite direction.

[The mask proof](../formal/FrontierResearch/Fibre/Window.lean) now accepts one-way transfer. The statement of `Body.masked` and every previous public theorem are unchanged. The combined run included [C013](../research/claims/C013.md) and all dependent modules. Incorporating [A024](../research/approaches/A024.md) did not change the formal files.

Tectonic rendered the [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/9d73e5e66fb4739a995d2b61b52539dcc33d4efd/output/pdf/one-test.pdf) in 20 pages. Pages 1, 19 and 20 were checked visually. Poppler found 81 URL annotations, including 74 links to main. All matched existing files. The additional external link opens the [manuscript](https://www2.tcs.ifi.lmu.de/~abel/tcs04.pdf#page=27) at §3.6. The other six targets are unchanged from the [previous check](height.md).
