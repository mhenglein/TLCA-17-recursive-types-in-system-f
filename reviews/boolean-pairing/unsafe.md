# Constructor test beyond C045

13 December 2026, #65. Checked source 4195917f41fa2197c28f451dc0cdfed0bec78cb5
on 6fdc1bd5c1ee7563b9f8b698e655854358b9084a. Compare those revisions
for the proof, examples, audit and [note](../../notes/boolean-pairing-unsafe.md).
No change to previously released files.

## Statement readback

The quantifier over alternative maps in selectorsAtBottom allows a
different input type. The compared values use the same carrier and
the same structural interpretation at bottom. They need not agree
on other inputs. atSite uses Has at the receiver's local context,
a compound pattern and a legal closed substitution. Its false flag
allows literal N. The recursor has no avoidance hypothesis.
noFull uses the two weakenings for closed terms to specialize
Algebra.Law to the open Boolean equation. The fixed outer term in
noSpine is essential. Its inner variable 5 is m after binding h, f,
g, j and b. activeSite checks j at index 2 under the additional q.
activeReader checks the open inverse using a finite conversion
certificate. Its normalization fuel of 32 and the original reader's
24 place no bound on the obstruction.

## Verification

Run in formal with Lean v4.33.1.

```sh
lake build FrontierResearch.BooleanPairing.Unsafe.Active
lake env lean ../results/boolean-pairing/unsafe/Audit.lean
lake env leanchecker --fresh FrontierResearch.BooleanPairing.Unsafe.Active
```

Build PASS, 198 jobs. [Audit](../../results/boolean-pairing/unsafe/axioms.txt)
PASS for 23 declarations, only subsets of propext, Classical.choice
and Quot.sound. From the clean repository root the command
`/opt/homebrew/bin/python3.12 scripts/reproduce.py --output /tmp/bp65-repro-4195917`
returned PASS. Its formal option was NOT RUN. The scoped Lean checks
above are separate. There is no search for constructors in this result.

## Independent read-only review

The reviewer checked the five new Lean files at 4195917 against C045,
the fixed shell, the open law and the reader example. No proof issue
was found. The reviewer flagged that noSpine does not prove a count of
distinct typed fillings. The note now states the quantified family
without a cardinality claim. No Lean source changed after review.

Fresh kernel replay PASS. leanchecker exited 0 with no diagnostics.
