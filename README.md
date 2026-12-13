# TLCA 17 · Recursive types in System F

Can System F define Mendler’s recursive types using βη conversion? **We have a partial negative result.** Several families of candidate types fail. We still need to exclude every finite representation for one allowed type operator or give one compositional definition covering them all.

**[Read the working paper (PDF)](output/pdf/one-test.pdf)** · [Editable LaTeX](paper/one-test.tex) · [Lean theorems](formal/FrontierResearch.lean) · [Original problem](https://tlca.di.unito.it/opltlca/problem17.pdf)

## What changed

- [Theorem 40](output/pdf/one-test.pdf#page=80) excludes the full open rule for types with [safe negative binders](research/claims/C031.md) whose proper closed parts are selectors. A selector has one result type and takes zero or more inputs of that same type. [Lean covers every finite arity](research/claims/C045.md), including zero.
- [Theorem 41](output/pdf/one-test.pdf#page=82) rules out a case operation at one fixed type with a word reader. This [mathematical proof](research/claims/C044.md) has [partial Lean coverage](results/direct.md).
- Arbitrary representations remain open. See the [precise gap](STATE.md#remaining-gap), [earlier results](docs/results.md) and [verification](results/selectors.md).

## Why this test matters

[Urzyczyn’s 1999 question](research/problem.md) concerns the recursive rule of [Mendler](sources/mendler.md). [Geuvers and Spławski’s inductive encoding](https://tlca.di.unito.it/opltlca/problem17.pdf) and [Spławski and Urzyczyn’s β-only impossibility result for Fold and Unfold](sources/icfp99.md) leave the βη question open.

[Régnier and Urzyczyn](https://arxiv.org/pdf/cs/0212005#page=3) proposed testing the operator P(X) = ∀B. B → X. An implementation must store any function of type P(T) in its representation type T and recover the same function. The equation must hold even when the input is a variable. [Theorem 2](research/claims/C008.md) excludes every T with all quantifiers at the front, among others.

[Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Review of Theorem 40](reviews/finite-selectors.md) · [Review of Theorem 41](reviews/direct.md)

## Check the result

From a clean checkout with Lean 4.33.1, Git and Python 3.11 or later, run `./formal/check.sh`. It checks the [axiom inventory](formal/audit.json) and replays the proof in the kernel. See the [Lean guide](formal/README.md) and [verification record](results/selectors.md).

Run `python3.12 scripts/check.py --experiments` for the repository checks and three groups of examples with [43](experiments/records/E001.md), [84](experiments/records/E002.md) and [63](experiments/records/E003.md) checks.

## Build the working paper

From the repository root with Tectonic 0.17.0, run

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir output/pdf paper/one-test.tex
```

For a standalone build, download just [one-test.tex](paper/one-test.tex) and run the same command without `--outdir output/pdf`, using `one-test.tex` as input. The bibliography is in the source. Tectonic may fetch standard packages on first use. [Lean verification](output/pdf/one-test.pdf#page=85) gives the proof map.

[Citation](CITATION.cff) · [License](LICENSE) · Codex assisted with the research, writing, Lean proofs and internal reviews.
