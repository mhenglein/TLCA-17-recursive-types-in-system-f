# TLCA 17 · Recursive types in System F

Can System F define Mendler’s recursive types using βη conversion? **We have a partial negative result.** Several families of candidate types fail. We still need to exclude every finite representation for one allowed type operator or give one compositional definition covering them all.

**[Read the working paper (PDF)](output/pdf/one-test.pdf)** · [Editable LaTeX](paper/one-test.tex) · [Lean theorems](formal/FrontierResearch.lean) · [Original problem](https://tlca.di.unito.it/opltlca/problem17.pdf)

## What changed

[Theorem 33, pp. 65–69](output/pdf/one-test.pdf#page=65) excludes [a family of representations](research/claims/C037.md) that combines higher-order functions with type choices. It covers both earlier families and their first mixed example, (B→B)→B together with ∀Z.Z→B. For the identity operator X, both program types have inhabitants. No pair satisfies the open equation.

In that example, the inputs need at most a constant times the number of available type tags. A handler can supply the square of that number of answers. The proof uses all alphabet sizes from four upward. A function taking a polymorphic argument, such as (∀Z.Z→B)→B, lies outside the new test.

## Why this test matters

[Urzyczyn’s 1999 question](research/problem.md) concerns the recursive rule of [Mendler](sources/mendler.md). [Geuvers and Spławski’s inductive encoding](https://tlca.di.unito.it/opltlca/problem17.pdf) and [Spławski and Urzyczyn’s β-only impossibility result for Fold and Unfold](sources/icfp99.md) leave the βη question open.

[Régnier and Urzyczyn](https://arxiv.org/pdf/cs/0212005#page=3) proposed testing the operator P(X) = ∀B. B → X. An implementation must store any function of type P(T) in its representation type T and recover the same function. The equation must hold even when the input is a variable. [Theorem 2](research/claims/C008.md) excludes every T with all quantifiers at the front, among others.

[Guide to the results](docs/results.md) · [Open questions](STATE.md#remaining-gap) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Independent reviews](reviews/arrays.md)

## Check the result

From a clean checkout with Lean 4.33.1, Git and Python 3.11 or later, run `./formal/check.sh`. It checks the [axiom inventory](formal/audit.json) and replays the proof in the kernel. See the [Lean guide](formal/README.md) and [verification record](results/arrays.md).

## Build the working paper

From the repository root with Tectonic 0.17.0, run

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir output/pdf paper/one-test.tex
```

The source includes its references. Tectonic may fetch standard packages on first use. See the [current checks](results/arrays.md) and [earlier branch audit](results/publication.md).

[Citation](CITATION.cff) · [License](LICENSE) · Codex assisted with the research, writing, Lean proofs and internal reviews.
