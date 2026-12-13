# TLCA 17 · Recursive types in System F

Can System F define Mendler’s recursive types using βη conversion? **We have a partial negative result.** Several families of candidate types fail. We still need to exclude every finite representation for one allowed type operator or give one compositional definition covering them all.

**[Read the working paper (PDF)](output/pdf/one-test.pdf)** · [Editable LaTeX](paper/one-test.tex) · [Lean theorems](formal/FrontierResearch.lean) · [Original problem](https://tlca.di.unito.it/opltlca/problem17.pdf)

## What changed

- [Theorem 36](output/pdf/one-test.pdf#page=65) permits negative type choices inside [higher-order inputs](research/claims/C038.md). The same proof fails at the intervening positive choice. [Lemma 4](output/pdf/one-test.pdf#page=67) gives a counterexample to the method.
- [Theorem 37](output/pdf/one-test.pdf#page=68) allows the selector ∀Z.Z→Z→Z at both signs, when it is the only closed proper component and [negative binders are safe](research/claims/C041.md). Increasing unions suffice even though arbitrary unions fail.
- Both results use the full open recursion equation. Arbitrary representation types still escape these tests. See the [precise gap](STATE.md#remaining-gap), [earlier results](docs/results.md) and [article comparison](results/article.md).

## Why this test matters

[Urzyczyn’s 1999 question](research/problem.md) concerns the recursive rule of [Mendler](sources/mendler.md). [Geuvers and Spławski’s inductive encoding](https://tlca.di.unito.it/opltlca/problem17.pdf) and [Spławski and Urzyczyn’s β-only impossibility result for Fold and Unfold](sources/icfp99.md) leave the βη question open.

[Régnier and Urzyczyn](https://arxiv.org/pdf/cs/0212005#page=3) proposed testing the operator P(X) = ∀B. B → X. An implementation must store any function of type P(T) in its representation type T and recover the same function. The equation must hold even when the input is a variable. [Theorem 2](research/claims/C008.md) excludes every T with all quantifiers at the front, among others.

[Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Review of Theorem 36](reviews/negchoices.md) · [Review of Theorem 37](reviews/selector.md)

## Check the result

From a clean checkout with Lean 4.33.1, Git and Python 3.11 or later, run `./formal/check.sh`. It checks the [axiom inventory](formal/audit.json) and replays the proof in the kernel. See the [Lean guide](formal/README.md) and [verification record](results/article.md).

Run `python3.12 scripts/check.py --experiments` for the repository checks and the [43 program examples](experiments/records/E001.md). See the [separate results](results/packages.md).

## Build the working paper

From the repository root with Tectonic 0.17.0, run

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir output/pdf paper/one-test.tex
```

For a standalone build, download just [one-test.tex](paper/one-test.tex) and run the same command without `--outdir output/pdf`, using `one-test.tex` as input. The bibliography is in the source. Tectonic may fetch standard packages on first use. [Lean verification](output/pdf/one-test.pdf#page=71) gives the proof map.

[Citation](CITATION.cff) · [License](LICENSE) · Codex assisted with the research, writing, Lean proofs and internal reviews.
