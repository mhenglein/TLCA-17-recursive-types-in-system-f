# Checks for the outer j[T] reader

13 December 2026, issue #67. Tested proof revision
2fc553b79e128d8ebabb92b777c1438fa34e5052. Compare with
7b28aaf747f764570081636b1ef4eb8c744f8676 for the five scoped Lean
modules, [note](../../notes/boolean-pairing-head.md) and audit.

## Readback

Head.hole uses j at 1, m at 5 and b at 0 in the package.
Under the new lambda the head u is 0. Lifting old shifts g and h
under q from 3 and 5 to 4 and 6. The fresh type argument is X at
type index 0. The encoder passes an actual T to j. The decoder,
the map to the empty type and the carrier are those from #65.

The raw noRule quantifies over any handler term and any step body.
The typed noFull uses a closed constructor and recursor to remove
the explicit extra weakenings. The open equation retains the same
term r[Y] s on both sides. The probes use two different type codes,
independent of any recursion depth. The proof chooses one after
the X tag has been fixed. The ground tests are in the semantic
observation of the step's map into T, with both required at once.
No constraint is imposed on type applications in the recursor.
The guard at T is proved for the specified family. It is not a
general translation theorem for all programs into T.

## Verification

Run in formal with Lean v4.33.1.

```sh
lake build FrontierResearch.BooleanPairing.Head.Law
lake env lean ../results/boolean-pairing/head/Audit.lean
lake env leanchecker --fresh FrontierResearch.BooleanPairing.Head.Law
```

Build PASS (225 jobs). [Audit](../../results/boolean-pairing/head/axioms.txt)
PASS for 25 declarations with subsets of propext, Classical.choice,
Quot.sound. Reader recovery uses a checked conversion certificate
with normalization fuel 32. The exclusion proof uses no search bound.

Clean reproduction PASS from the repository root with
`/opt/homebrew/bin/python3.12 scripts/reproduce.py --output /tmp/bp67-repro-2fc553b`.
Its formal option was NOT RUN. The targeted Lean checks are separate.

Fresh kernel replay PASS. leanchecker exited 0 with no diagnostics.

## Independent read-only review

The reviewer read the five scoped modules against the last hole of
#65. They confirmed the lift under u, the open inverse and projections,
the two distinct probe responses, the selector and pattern repair,
the unrestricted recursor typing and the specialization of noRule.
No proof concern was reported. The reviewer also confirmed that
the exclusion fixes shell (hole k) and supplies no alternative
reader with a different continuation head. The reviewer made no
edits and did not run builds.
