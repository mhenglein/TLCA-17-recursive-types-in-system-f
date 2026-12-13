# Child package checks

13 December 2026 · 17-construct · [issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) · [proof and controls](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f432a405adcc849b994c929bf87784d0dcf897ce)

**Result.** Three exclusions at one closed N. The [proof note](../../notes/positive-encoding.md) gives the exact types and quantifiers. No result here excludes every successor at N or settles TLCA 17.

Started at `3fa888a964d97bf3151cd00b9068cd540fd83d60`. The branch advanced to verified main `9922be9ac05b340ff8559b8bf552e9c704a7da6e` before the first commit. All proof and program files below are pinned by the proof commit. The shared imports, audits, records, paper and experiment manifest are unchanged. The scoped Lean build and Python run are therefore separate from the shared checks.

**Integration note.** This receipt describes the scoped proof commit above. The [current checks](../packages.md) include shared imports, audits and [E001](../../experiments/records/E001.md). The registered script preserves all 43 outcomes. It reports exhaustion as JSON with status UNKNOWN. The old script hash and exit code below apply only to the [original script](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/f432a405adcc849b994c929bf87784d0dcf897ce/experiments/positive_encoding/check.py).

## Lean

Used Lean 4.33.1, Lake 5.0.0-src+819816b and one Lean worker in the isolated worktree. From the formal directory run

```sh
export LEAN_NUM_THREADS=1
lake build FrontierResearch.PositiveEncoding.Relay
lake env leanchecker --fresh FrontierResearch.PositiveEncoding.Relay
```

Both passed. The second command replayed the entire import graph of the new module. The [definitions](../../formal/FrontierResearch/PositiveEncoding/Words.lean) use the repository's [explicit calculus](../../formal/FrontierResearch/SystemF.lean) with separate term and type indices. Read back the types, programs, [Next](../../formal/FrontierResearch/PositiveEncoding/Children.lean), [Case](../../formal/FrontierResearch/Stream/Case.lean) and declarations. No admitted proof or new axiom. Each of the following seven declarations reported exactly `propext`, `Classical.choice` and `Quot.sound` with `#print axioms`.

| Declaration in F17.PositiveEncoding | Scope |
| --- | --- |
| [liveTyped](../../formal/FrontierResearch/PositiveEncoding/Live.lean) | Direct live constructor has type N→N for every typed word reader. |
| [relayTyped](../../formal/FrontierResearch/PositiveEncoding/Relay.lean) | Arbitrary builder constructor has type N→N for every closed Q and typed p,d. |
| [noPacked](../../formal/FrontierResearch/PositiveEncoding/Reader.lean) | A separate reader alone fails the successor equation for Q in the stated grammar. |
| [noLive](../../formal/FrontierResearch/PositiveEncoding/Live.lean) | Even with a live call the direct word constructor fails the successor equation. |
| [noCase](../../formal/FrontierResearch/PositiveEncoding/Live.lean) | The corresponding two-law exclusion. |
| [Signal.atMostOne](../../formal/FrontierResearch/PositiveEncoding/Signal.lean) | Necessary test on every successor at this N that satisfies both C021 equations for some z,h. |
| [noRelay](../../formal/FrontierResearch/PositiveEncoding/Relay.lean) | No arbitrary builder of the specified type with the original call and separate reader passes both equations. |

The two-law hypothesis in noRelay matters. A builder can return the live call on the child. This reduces to the identity successor by βη and passes the successor equation alone. No uniqueness of iteration, cost model, equality by parametricity or identification of data agreeing on numerals is used.

## Independent calculations

Use Python 3.11 or later. Run `python3.12 experiments/positive_encoding/check.py` at the root. Python 3.12.5 and 3.13.14 both passed 43 checks. No dependencies, seed, external inputs or search. The [script](../../experiments/positive_encoding/check.py) builds separate named syntax, checks types before and after reduction, substitutes with renaming and compares α-normalized results. It reports UNKNOWN and exits 2 on exhaustion. It used 615 cached term and type βη contractions under a limit of 20,000. Its SHA-256 is `9e224f93384cbce59c9054e243d9bd5de57dedc8053f3f543f715cdda88a3b4e`.

* Checked rejection of the direct cast, both η laws and capture avoidance.
* The direct reading fixes zero and commutes with successor on an open term. It succeeds for children 0 through 3. On a variable the normal form retains the round trip.
* The identity builder passes only the successor equation. A changed-handler scheme passes both equations when the type changes from N(W) to N(G(W)). Keeping W and using the pair fold fails on an open word. A probe exposes the remaining word equation inside E.

Lean proves the three exclusions independently of these controls. The argument for the changed-handler scheme is an ordinary proof in the note. It is separate from the Lean declarations.

## Project checks

A clean `python3 scripts/reproduce.py --output <unused-directory-outside-checkout>` at the proof commit passed all 35 infrastructure tests. The receipt reports `INFRASTRUCTURE_ONLY` with the registered experiments and formal phase `NOT_RUN`. Checked the eight source hashes from that clone against the worktree. The shared audit in `./formal/check.sh` passed for 158 declarations. See the issue for final replay status and branch readback. No CI workflow was dispatched.
