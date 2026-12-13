# Lean milestone · 13 December 2026

Checked source [61ff616b316cfc0c3d042716b3675da79141892b](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/61ff616b316cfc0c3d042716b3675da79141892b), Lean 4.33.1. The whole formal tree is pinned by Git. SHA-256 of the root module is `181506972ef6bbbbd10612aa43d2c26b720744de999c14814de60dc47150ec33`. SHA-256 of the inventory is `2096a3edeb074b47ecef4a8eccafb1e6919ca32a3f1c6cd5a33eb4d5c70b0f42`.

A clean, nonlocal Git clone ran `./formal/check.sh` successfully. The source tree was clean before and after. This used the installed runtime. A standalone invocation of leanchecker outside Lake could not find the executable. The checked script uses Lake's environment.

| Check | Outcome |
| --- | --- |
| Build the Lean package | PASS |
| Compare 11 declarations with [the exact inventory](../formal/audit.json) | PASS |
| Replay the FrontierResearch modules from their imports | PASS |
| Replay the root and its imports with leanchecker --fresh | PASS |
| Bounded search | NOT RUN, no search result is used |
| General impossibility for every carrier | OPEN |

[Public statements](../formal/FrontierResearch.lean) include the combined implication `mendler_bound`. Only the core axioms `propext`, `Classical.choice` and `Quot.sound` occur in the audit. Each entry has its own exact set. A prior run on 9419a66 had ten declarations, before adding the semantic boundary example.

The paper was rendered with Tectonic 0.17.0. Poppler reported four A4 pages. The pages were inspected after rendering. See [mathematical and formal readings](../reviews/first-reading.md).
