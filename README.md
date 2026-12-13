# TLCA 17 · Recursive types in System F

Can System F define Mendler’s recursive types using βη conversion? **We have a partial negative result.** Several families of candidate types fail. We still need to exclude every finite representation for one allowed type operator or give one compositional definition covering them all.

**[Read the working paper (PDF)](output/pdf/one-test.pdf)** · [Editable LaTeX](paper/one-test.tex) · [Lean theorems](formal/FrontierResearch.lean) · [Original problem](https://tlca.di.unito.it/opltlca/problem17.pdf)

## What changed

[Theorem 30, pp. 52–55](output/pdf/one-test.pdf#page=52) rules out all constructor and recursor pairs for [a family of candidate types](research/claims/C034.md) at every finite depth. In the depth-one example, each program type has an inhabitant for the identity operator X. The required equation still fails. One input can return at most four different codes in the test, while a handler can return sixteen.

[Theorem 29](output/pdf/one-test.pdf#page=51) shows why the previous test failed on that example. [Issue 42](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/42) investigates inputs that can repeatedly transform an answer. That extension remains unproved.

## Why this test matters

[Urzyczyn’s 1999 question](research/problem.md) concerns the recursive rule of [Mendler](sources/mendler.md). [Geuvers and Spławski’s inductive encoding](https://tlca.di.unito.it/opltlca/problem17.pdf) and [Spławski and Urzyczyn’s β-only impossibility result for Fold and Unfold](sources/icfp99.md) leave the βη question open.

[Régnier and Urzyczyn](https://arxiv.org/pdf/cs/0212005#page=3) proposed testing the operator P(X) = ∀B. B → X. An implementation must store any function of type P(T) in its representation type T and recover the same function. The equation must hold even when the input is a variable. [Theorem 2](research/claims/C008.md) excludes every T with all quantifiers at the front, among others.

[Guide to the results](docs/results.md) · [Open questions](STATE.md#remaining-gap) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Independent reviews](reviews/finite.md)

## Check the result

From a clean checkout with Lean 4.33.1, Git and Python 3.11 or later, run `./formal/check.sh`. It checks the [axiom inventory](formal/audit.json) and replays the proof in the kernel. See the [Lean guide](formal/README.md) and [verification record](results/finite.md).

## Build the working paper

From the repository root with Tectonic 0.17.0, run

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir output/pdf paper/one-test.tex
```

The source includes its references. Tectonic may fetch standard packages on first use. [Publication checks](results/publication.md) record the edition and branch review.

[Citation](CITATION.cff) · [License](LICENSE) · Codex assisted with the research, writing, Lean proofs and internal reviews.
