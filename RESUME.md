# TLCA 17 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/4b208dd1e6cd7df44d86dfddaa17401937cf410a) · [Coordination issue](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · [Previous draft](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/c7ff6ce7d158c687c5cc941e6f7922f75f3bc7ba)

Main is at `4b208dd1e6cd7df44d86dfddaa17401937cf410a`. The research checkout was at `4dcc1415d9ba293cf9d68f2f9d4f26fa3a0292a1` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

C112 supersedes the last draft. Test whether an actual encoder can retain the root and intermediate observations required by the decoder across arbitrarily long jumps. The weak path condition already holds at a type with no split.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

The files match main. The previous draft is superseded. Only this resumption note is additional.
