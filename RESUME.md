# TLCA 17 · Research checkpoint

14 December 2026 · [Research issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Earlier snapshot](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/ddf1babd9e22437fc90c42ea7f306fd3eccd7e4f)

This is an archive of work on the earlier [baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/58c5e6cb101e26e5fbcbe55e6c6c10b4cd7a4a99). [Current main](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/0a3fe9889b5bce34754072e4b61f9fb354c2ef05) supersedes this branch for active research. The original issue was parked during the transition to exploration mode. Follow the current STATE.md and global-route issues. Keep the freeze on new Lean files and LaTeX work. Do not merge this snapshot.

## Verification and limits

C134 forces one charged terminal to see all selected rows. The local verification record covers 682 declarations on the worker tree. It does not identify an arbitrary representation or provide a contradiction for every carrier.

This snapshot includes work through `bdc7f64d938e860c3cd86f4328ef69abeb2e9183` with 0 additional selected working files. Integration checks covered file integrity and scope. The full provisional tree has not been certified.

## Next test

Compare the C134 condition to the fixed pair in C153. Seek a semantic invariant applying to every constructor, or a uniform construction. Verify the split for arbitrary open inputs before claiming a solution.

Recheck ownership and the current default branch before resuming. Preserve later changes and keep source claims distinct from checked results.

## Files changed from the baseline

- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/KeyChanges/Agreement.lean`
- `formal/FrontierResearch/KeyChanges/Choice.lean`
- `formal/FrontierResearch/KeyChanges/Connect.lean`
- `formal/FrontierResearch/KeyChanges/Construct.lean`
- `formal/FrontierResearch/KeyChanges/Controls.lean`
- `formal/FrontierResearch/KeyChanges/Copy.lean`
- `formal/FrontierResearch/KeyChanges/Data.lean`
- `formal/FrontierResearch/KeyChanges/Forced.lean`
- `formal/FrontierResearch/KeyChanges/Greatest.lean`
- `formal/FrontierResearch/KeyChanges/Outer.lean`
- `formal/FrontierResearch/KeyChanges/Policy.lean`
- `formal/FrontierResearch/KeyChanges/Project.lean`
- `formal/FrontierResearch/KeyChanges/Read.lean`
- `formal/FrontierResearch/KeyChanges/Recolor.lean`
- `formal/FrontierResearch/KeyChanges/Request.lean`
- `formal/FrontierResearch/KeyChanges/Results.lean`
- `formal/FrontierResearch/KeyChanges/Route.lean`
- `formal/FrontierResearch/KeyChanges/Rows.lean`
- `formal/FrontierResearch/KeyChanges/Signal.lean`
- `formal/FrontierResearch/KeyChanges/Source.lean`
- `formal/FrontierResearch/KeyChanges/Stable.lean`
- `formal/FrontierResearch/KeyChanges/Streams.lean`
- `formal/FrontierResearch/KeyChanges/Walk.lean`
- `formal/FrontierResearch/LocalCharges/Balance.lean`
- `formal/FrontierResearch/LocalCharges/Clean.lean`
- `formal/FrontierResearch/LocalCharges/Common.lean`
- `formal/FrontierResearch/LocalCharges/Controls.lean`
- `formal/FrontierResearch/LocalCharges/Diagonal.lean`
- `formal/FrontierResearch/LocalCharges/Family.lean`
- `formal/FrontierResearch/LocalCharges/Fresh.lean`
- `formal/FrontierResearch/LocalCharges/Offers.lean`
- `formal/FrontierResearch/LocalCharges/Pair.lean`
- `formal/FrontierResearch/LocalCharges/Results.lean`
- `formal/FrontierResearch/LocalCharges/RowKey.lean`
- `formal/FrontierResearch/LocalCharges/Same.lean`
- `formal/FrontierResearch/LocalCharges/Shift.lean`
- `formal/FrontierResearch/LocalCharges/ShiftAt.lean`
- `formal/FrontierResearch/LocalCharges/Source.lean`
- `formal/FrontierResearch/LocalCharges/Witness.lean`
- `formal/FrontierResearch/MarkerChanges/Background.lean`
- `formal/FrontierResearch/MarkerChanges/Bag.lean`
- `formal/FrontierResearch/MarkerChanges/Controls.lean`
- `formal/FrontierResearch/MarkerChanges/Count.lean`
- `formal/FrontierResearch/MarkerChanges/Decrease.lean`
- `formal/FrontierResearch/MarkerChanges/Forest.lean`
- `formal/FrontierResearch/MarkerChanges/Invariant.lean`
- `formal/FrontierResearch/MarkerChanges/Members.lean`
- `formal/FrontierResearch/MarkerChanges/Move.lean`
- `formal/FrontierResearch/MarkerChanges/Prices.lean`
- `formal/FrontierResearch/MarkerChanges/Results.lean`
- `formal/FrontierResearch/MarkerChanges/Route.lean`
- `formal/FrontierResearch/MarkerChanges/Signals.lean`
- `formal/FrontierResearch/MarkerChanges/Single.lean`
- `formal/FrontierResearch/MarkerChanges/Slot.lean`
- `formal/FrontierResearch/MarkerChanges/Streams.lean`
- `formal/FrontierResearch/MarkerChanges/Supply.lean`
- `formal/FrontierResearch/MarkerChanges/Switch.lean`
- `formal/FrontierResearch/MarkerChanges/Target.lean`
- `formal/FrontierResearch/MarkerChanges/Terms.lean`
- `formal/FrontierResearch/MarkerChanges/Transfer.lean`
- `formal/FrontierResearch/MarkerChanges/Visible.lean`
- `formal/FrontierResearch/MarkerChanges/Walk.lean`
- `formal/FrontierResearch/ProperArguments/Address.lean`
- `formal/FrontierResearch/ProperArguments/Projection.lean`
- `formal/FrontierResearch/ProperArguments/Results.lean`
- `formal/FrontierResearch/ProperArguments/Stream.lean`
- `formal/audit.json`
- `notes/key-changes.md`
- `notes/local-charges.md`
- `notes/marker-changes.md`
- `research/INDEX.md`
- `research/approaches/A136.md`
- `research/approaches/A137.md`
- `research/approaches/A138.md`
- `research/claims/C132.md`
- `research/claims/C133.md`
- `research/claims/C134.md`
- `research/registry.json`
- `results/arbitrary-carrier/checks.md`
- `reviews/key-changes.md`
- `reviews/local-charges.md`
- `reviews/marker-changes.md`
