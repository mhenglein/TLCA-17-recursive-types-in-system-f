# TLCA 17 · Research checkpoint

15 December 2026 · [Main](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/5d84a80d41a2c330305b0dc25b90c1b887346a88) · [Issue 117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · [Previous draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/5788d606208389dbbc24de496bcd37a26561ec26)

This is a provisional research checkpoint. Use the current Global Attack Board on main. Older formal files remain archived. No new formalization or typesetting was performed.

## [Trace the step through the local binder lists](notes/global-continuation.md)

The draft follows the actual substitutions at recurring step calls. It separates constraints on the first map and the payload. An ordinary iterator passes the payload test alone. The 19 spine checks and 15 continuation checks passed, as did the infrastructure gate.

## Next check

Can the first map and payload tests hold simultaneously for every substitution at a recurring site? The general System F representation problem remains open.

Research checkout through `970514cc2da8d666bba92127aeb515395cb60734`. Recheck the issue for current ownership before resuming.
