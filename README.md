# TLCA 17 · Recursive types in System F

**Can System F define Mendler’s recursive types using βη conversion?** The working paper gives a **negative answer** for a [compositional definition that preserves System F](sources/word-transfer.md). The obstruction works at one positive body, `Z(X) = ∀A.(X → A) → A`, for every carrier type written as a finite expression. This places no bound on the number of its inhabitants. It allows any common finite context of extra variables.

**[Read the paper (PDF)](output/pdf/word-transfer.pdf)** · [Editable LaTeX](paper/word-transfer.tex) · [Lean theorem](proof/Printed.lean#L9-L27) · [Independent reviews](reviews/word-transfer.md) · [Checks](results/word-transfer.md)

**Reading guide.** Page 1 illustrates why the direction of recovery matters. Page 2 connects the historical rules to the exact Lean declarations. The [source comparison](sources/word-transfer.md) distinguishes the interpretation of the question from the checked theorem. For citation, use the [versioned metadata](CITATION.cff).

## Why the definition fails

The recursor would recover a fresh `p : Z(S)` after encoding it in `S`. A finite word attached to a type cannot decrease under such recovery. Yet `Z(S)` extends the greatest word of `S` by one letter. For example, `I = ∀X.X → X` has greatest word `[1]`, and `Z(I)` admits `[1,1]`. The [new proof](proof/Descent.lean#L82-L135) follows copied arguments through a single execution. It needs no chain assumption from the [earlier conditional draft](experiments/trace-replay-117/README.md).

[Urzyczyn’s question](https://tlca.di.unito.it/opltlca/problem17.pdf) distinguishes [Mendler’s recursive rule](sources/mendler.md) from Geuvers and Spławski’s inductive encoding. [Spławski and Urzyczyn](sources/icfp99.md) proved the β-only obstruction for fold and unfold. [Régnier and Urzyczyn](sources/retractions.md) proposed a different test using the reader `∀B.B → X`.

**Scope and review.** The two arrow domains in Z give positivity. A system limited to strictly positive bodies need not implement Z. The reader admits [input recovery](research/claims/C048.md). Its full recursion law at arbitrary carriers remains open here. The [precise theorem](research/claims/C154.md) passed independent kernel replay. A fresh AI reader accepted the revised proof under this interpretation. A separate review checked the Lean definitions against the sources. These are internal reviews.

**Further work.** [Shorten the proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/121) and [test the strictly positive reader](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/118). Neither question is a premise of the negative answer.

## Check the direct proof

With Python 3.12 and Lean 4.33.1 including `leanchecker`, run

```sh
python3.12 -B proof/verify.py
```

The [standalone proof](proof/README.md) uses only the files in `proof/`. The command checks the [40 module hashes](proof/sources.sha256), compiles with warnings as errors, compares [85 exact axiom lists](proof/axioms.txt) and replays all dependencies in a fresh kernel. [Open quantifiers](proof/OpenTarget.lean) · [Review discussion](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117)

For the [four earlier type families](research/claims/C155.md), add `--guide`. That also checks two supplemental modules and 14 further axiom lists in one replay.

## Earlier results and papers

| Working paper | Reading copy | Editable source |
| --- | --- | --- |
| What the tests establish, updated with four consequences | [PDF](output/pdf/current-results.pdf) | [LaTeX](paper/current-results.tex) |
| One test for Mendler recursion in System F | [PDF](output/pdf/one-test.pdf) | [LaTeX](paper/one-test.tex) |
| Mutual retractions without isomorphism in System F | [PDF](output/pdf/open-retractions.pdf) | [LaTeX](paper/open-retractions.tex) |
| Input recovery and iteration without Mendler recursion | [PDF](output/pdf/joint-carrier.pdf) | [LaTeX](paper/joint-carrier.tex) |

[Earlier checkpoints and proof links](notes/earlier-reader-tests.md) · [Source question](research/problem.md) · [Claim index](research/INDEX.md) · [Bibliography](sources/README.md) · [Results](docs/results.md)

## Check the earlier formal results

For the earlier formal library, run `LEAN_NUM_THREADS=1 ./formal/check.sh`. See the [library guide](formal/README.md) and [checks](results/recursive-call.md). Run `python3.12 scripts/check.py --experiments` for repository checks and E001–E004. The [standalone check](#check-the-direct-proof) covers the new theorem.

## Build the working paper

For each paper, run its command with Tectonic 0.17.0 from the repository root.

```sh
export RAYON_NUM_THREADS=1
SOURCE_DATE_EPOCH=1797292800 tectonic -Z deterministic-mode --outdir output/pdf paper/word-transfer.tex
SOURCE_DATE_EPOCH=1797292800 tectonic -Z deterministic-mode --outdir output/pdf paper/current-results.tex
SOURCE_DATE_EPOCH=1797206400 tectonic -Z deterministic-mode --outdir output/pdf paper/joint-carrier.tex
export SOURCE_DATE_EPOCH=1797120000
tectonic -Z deterministic-mode --outdir output/pdf paper/open-retractions.tex
tectonic -Z deterministic-mode --outdir output/pdf paper/one-test.tex
```

Run `python3.12 -B scripts/check_papers.py` with Tectonic 0.17.0 to compare all five PDFs byte for byte and check the article’s Lean declaration links. [GitHub Actions](.github/workflows/papers.yml) runs the same check on changes to the articles, outputs or Lean sources.

Each LaTeX file includes its own bibliography. For a standalone build, use the filename alone and omit `--outdir output/pdf`. Tectonic may fetch standard packages on first use.

[Citation](CITATION.cff) · [License](LICENSE) · Codex assisted with the research, writing, Lean proofs and internal reviews.
