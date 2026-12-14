# Review of simultaneous traces and path reuse

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7708895176) · [Argument](../notes/family-traces.md) · [Checks](../results/family-traces/checks.md)

**Verdict.** The three scoped results are supported. They leave the
general question open. This was internal review with two independent
read-only workers, followed by a readback of the final theorem
statements and a fresh kernel replay. No external review is claimed.

## Source and scope

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks
for the recursive types of 1987. Check the [Mendler rule](../sources/mendler.md)
and [1999 interpretation](../sources/icfp99.md). H(U) uses U once
under two arrow domains on the path from its root. The premise of
[required](../formal/FrontierResearch/FamilyTraces/Result.lean)
uses a closed constructor and recursor with the actual open computation,
including the identity and recursive call. It uses the
[C100 specialization](../formal/FrontierResearch/CarrierAmplification/Full.lean)
at the same constructor. No property of a mere iterator is substituted.
The two positive controls use the body types of their own retractions.

## First audit

The first reader checked the family typing and the reduction to
common paths from the proof recorded at `14d1422`. In the reverse
direction a coordinate may have no demands. There is then no tuple
in the domain grid. This fact proves exactly the required mixed
decoder comparison via another application of the encoder. It gives
no free choice of an output token. Every auxiliary request must be
supplied at zero. The same reader checked the raw syntax and singleton
table failure from `988678d`.

The menu invariants admit every relation when all label sets are empty.
The stronger local condition at proper subtuples of the selected label
sets is used only in the path argument. The extra coordinate has a
separate terminal label and distinct answers. Erasing it preserves
the signed paths by induction. The original coordinates need no
freshness. The two occurrences for a row have opposite signs. Different
rows may repeat both paths. Agreement is on the choices of syntax
branches. Within a demand bag each coordinate may choose its own member.

A concern about missing grading hypotheses was resolved by checking
[sameWeight](../formal/FrontierResearch/ExactResources/Weight.lean)
and [bothWays](../formal/FrontierResearch/AddressPrices/Meaning.lean).
Both take raw traces. The raw control does satisfy the integer and raw
cost conclusions. It fails typed membership, as witnessed in
[Obstruction](../formal/FrontierResearch/FamilyTraces/Obstruction.lean).

## Second audit

The second reader checked the parity family at `e331cee`.
The token b fails at I on every nonempty family. An empty bag makes
the grid true. At U₀ that truth forces the failing result, so a
missing request gives a false leaf. At higher levels the two negative
continuations give a disjunction. Existence of a common path is a
direct independent description of the test. The two implementations
are related by [common](../formal/FrontierResearch/FamilyTraces/Tree.lean).

The same involution works for all retained entries, with no auxiliary
bag. It depends on which row was dropped. The impossibility proof
excludes every typed forward program realizing the specified entries,
including ones that are not permutations. It says nothing about
alternative target tokens. A type with no token in a chosen web would
supply no seed. The C120 forest, for example, has leaf 0.

## Final checks

At `04de5fc` the path lemma uses the same contradiction for both
signs. The parity result now explicitly covers repeated indices by
a finite list length argument. The raw control commutes with
relabeling by the two slot equations and additivity on bags. The
exact table statement follows by the raw inverse and the singleton
decoder entry. In particular no type judgment for the raw constants
is assumed. The proof of nonexistence of any split at J at the end of
`sharp` is the independent imported [C124](../research/claims/C124.md).

The [audit](../results/family-traces/Audit.lean) checks every generated
declaration in the 24 modules. The proof tree is identical for the
separate and combined checks. See the recorded hashes and results.
