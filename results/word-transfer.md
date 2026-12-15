# Check the word-transfer argument

15 December 2026 · [C154](../research/claims/C154.md) · [Input revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/daf09667dff0e3d6b67a2ea38f0f6a285228c09c) · [Readback](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7748387473) · [Review](../reviews/word-transfer.md)

The proof test is separate from the large default library. From a clean tree with Python 3.12 and the pinned [Lean toolchain](../formal/lean-toolchain), run

```sh
python3.12 -B proof/verify.py
```

To check just the [portable proof](../proof/README.md), copy `proof/` to a machine with Lean 4.33.1 including `leanchecker` and run `python3.12 -B verify.py` there. No Lake projects, Mathlib, Git history, GitHub CLI or network lookups are used in the portable check. [Read the hypotheses](../proof/Printed.lean) and [specifications](../proof/OpenTarget.lean). The [audit](../proof/Audit.lean) prints them in the checker output.

The 40 Lean files, source manifest, exact axiom lists and toolchain pin match the [original export](../experiments/trace-replay-117/standalone/README.md) byte for byte. The export can be reconstructed with `python3.12 -B experiments/trace-replay-117/standalone/assemble.py --extract`. The direct check reads only the files in `proof/`. The [checker](../proof/verify.py) now has an optional `--guide` mode for the [four further applications](owned-child.md). This adds two modules and 14 checks without changing the core proof. The script at the [portable proof revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/3c7a76bc3d51a38e2263021545618c7106e53242/proof/verify.py) is the original verifier.

**Standalone copy check at 3c7a76b.** PASS on 15 December 2026. Exported just `proof/` from the Git index into an empty directory. All 45 files other than the reading guide matched the original export, including the license. Recompiled all 40 modules there with warnings as errors. The 85 exact axiom lists and fresh kernel replay passed. The resulting `Audit.log` matched the digest below. This was separate from the generic project checks.

## Second review candidate

15 December 2026 · [Paper](../output/pdf/word-transfer.pdf) · [Source](../paper/word-transfer.tex) · [Objections and resolutions](../reviews/word-transfer.md#adversarial-review-of-the-second-candidate) · [Integration and check receipts](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/122)

The [first candidate](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/79230a2a3ca9e8bd78c15c9339d9fd40a9c58c4a) remains available. The approved question is unchanged. The proof tree `28acb32f7752d4154b56ec06bbef4c3c88761fd4` matches both that candidate and [the revision linked by the paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/bdb251766ab4a71aa7d56cfa333c0a3d9fdc09c3/proof). The [current source comparison](../sources/word-transfer.md#from-each-open-rule-to-the-proof) adds a table mapping each requirement to Lean.

* **Article.** Tectonic 0.17.0, one worker, epoch `1797292800`. All 20 A4 pages were rendered and inspected. The 79 internal jumps resolve. The 44 external annotations point to the same 37 destinations as before. The 23 declaration links match the checkout. Run `python3.12 -B scripts/check_papers.py` for all five byte comparisons and the declaration check.
* **Links.** Across the five PDFs all 175 internal jumps resolve. GitHub returned matching objects for all 388 distinct file links. Of 20 other URLs after removing page fragments, 18 returned HTTP 200. The [1999 DOI](https://doi.org/10.1145/317636.317789) led to HTTP 403 at ACM. The [1985 DOI](https://doi.org/10.1145/22145.22175) in the retractions paper redirected to HTTP. We stopped before that insecure redirect. Crossref confirmed both entries ([1999](https://api.crossref.org/works/10.1145/317636.317789), [1985](https://api.crossref.org/works/10.1145/22145.22175)). The [1999 manuscript](../sources/icfp99.md) was accessible.
* **Additional local checks.** Lean 4.33.1 compiled the 37 modules imported through Printed and six reviewer modules with warnings as errors. Fresh kernel replay passed. The tests compared independent simultaneous substitution, typing and conversion with the published definitions, checked the single-result specialization and exercised the four paper objections. They reuse the transfer theorem. The six test modules are outside the release and the counts for the [portable check](../proof/README.md).

```text
cf7e03d5320192dc830a8cc2eb0fb398197cfe3688456383de73747e500da041  paper/word-transfer.tex
aaaa7dbc35e3d4cdefb9463549194cdd0b576c88f6477be3cb3dd5ce6a1aafd6  output/pdf/word-transfer.pdf
```

## Public main

**PASS on 15 December 2026.** The integrated proof, [article](../output/pdf/word-transfer.pdf) and [guide](../output/pdf/current-results.pdf) are together at [cc80a9e8f3c7778ab712c560e334c55650a15292](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/cc80a9e8f3c7778ab712c560e334c55650a15292). All 2,210 GitHub blob IDs matched the tested tree. A fresh public clone and direct downloads confirmed all five PDFs, their LaTeX sources and the README targets. [Build digests and link checks](owned-child.md#publication-checks) · [Integration and ownership](../reviews/parallel-integration.md).

* [Independent check](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7750298468) at [bbc1f20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bbc1f20863601433cb111c52bf42852dbbdde1ed) reproduced the 19-page article and replayed all 42 modules. The proof directory and main article are byte-identical at the integrated revision.
* [Standalone CI](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/actions/runs/49651876164) on Linux x86-64 ran `python3 -B proof/verify.py --guide` on Lean 4.33.1. All 42 module hashes and both sets of exact axiom lists (85 and 14) matched. GuideAudit and all imports passed fresh kernel replay. The default 40-module command also passed from a clean GitHub checkout on macOS arm64 with the Audit.log digest below.
* [Research CI](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/actions/runs/49651876048) and local clean reproduction passed for the same revision, including E001–E004. The generic formal gate was **NOT RUN**. The earlier library was unchanged. The standalone proof has its own check.
* [Main result](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7750487741) · [Four closed consequences](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/120#issuecomment-7750491057) · [Separate strictly positive question](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/118#issuecomment-7750494271). The result uses the [historical rule](../sources/word-transfer.md) for a definition preserving System F.

## Direct test at daf09667dff0e3d6b67a2ea38f0f6a285228c09c

| Check | Evidence |
| --- | --- |
| Input | PASS. Clean index export. All 1,344 selected project and input files matched the committed checkout, including the base calculus, license and toolchain. All 70 changed blob IDs matched GitHub. |
| Assembly | PASS. The [module list](../experiments/trace-replay-117/standalone/sources.sha256) contains 40 SHA-256 hashes. The script checks import order and reachability from Audit. No undeclared library project or assembly from a mutable issue comment is required. |
| Compilation | PASS. Lean 4.33.1 release build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Each module compiled with `-j1 -DwarningAsError=true` in a fresh output directory. |
| Dependencies | PASS. [Exact lists](../experiments/trace-replay-117/standalone/axioms.txt) for 85 declarations matched. Two depend on no axioms, 11 on propext, nine on propext and Quot.sound, and 63 on propext, Classical.choice and Quot.sound. The last group includes the transfer and both main open statements. No admitted step or assumed parity premise. |
| Kernel | PASS. `leanchecker --fresh -v Audit` returned success and reported fresh replay. Audit reaches every listed module through imports. |
| Controls | PASS. Identity, the two directions at I and Z(I), a two-domain positive occurrence, a disallowed negative occurrence, an out-of-scope variable, an open pair of program variables, a copied gate and a private quantified compound. [Map of declarations](../experiments/trace-replay-117/standalone/README.md). |
| Deliberate damage | PASS. In a temporary copy, changing the carrier scope in Printed failed its hash. Renaming a declaration or dropping a row failed the exact audit. An extra dependency added to both the expected text and the simulated report failed the allowlist. These exercise the checker, separately from the mathematical controls. |
| Repository | PASS. `python3.12 scripts/research.py check`, `python3.12 scripts/check.py`, `git diff --check`, then `python3.12 scripts/reproduce.py --output <fresh-outside-directory>` from the committed revision. 44 infrastructure tests and E001–E004 passed. Existing warning for 277 Lean modules outside the default imports. |
| Generic formal gate | NOT RUN. No change to the formal library. The infrastructure pass alone would not check these theorems. |

SHA-256 digests for comparison

```text
2a7385532f1d64ba1e441c38c04db5805515c90af40b04dd976b4071016d232b  sources.sha256
de9f9f98b4162b2ddd0839c0fb37b760f2fa5fd9ab04ef9b5c4645ec98cf3005  axioms.txt
66d7f737941d2fc3dab56b16601b3d733da3fc31a9c3b583c52e9a9fd1355a76  Audit.log
```

The log digest identifies the run above. The source and exact dependency checks are enforced by the script. No portable byte-identity requirement for terminal logs is assumed.

## Separate evidence

* [Independent replay of daf0966](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7748455770) from an isolated checkout passed all 40 module hashes, all 85 exact lists and fresh replay. The reviewer read back the hypotheses of `TLCA17.transfer` and `TLCA17.noMendler`. The [pinned checker](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean#L36-L38) replays imported and local constants using the Lean kernel. It uses the same kernel implementation as the compiler.
* [92963d9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7747817316) passed from a clean single-revision GitHub checkout before Printed was added. Of its 39 Lean modules only Audit changed. The earlier test had 77 dependency rows.
* [Joint occurrence check](../experiments/trace-replay-117/standalone/Compatibility.md) used a different set of 85 axiom comparisons and fresh kernel replay. This is an interface test against [the independent branch](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c3c9db4eb8b59d89820c38726d650d933cabae38). It adds no premise to the direct test.
* [Historical package](../experiments/trace-replay-117/README.md) retains the initial conditional argument and its inputs. Its attachment and earlier paper are records of review, not the current proof.

The [issue record](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) gives the verified GitHub revisions and later integration state. No result here depends on a finite search bound.

## Article and proof sources

The [proof revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3c7a76bc3d51a38e2263021545618c7106e53242) was checked against a new single-branch GitHub clone. The whole `proof/` directory matched the isolated tested copy. All 2,197 GitHub blob IDs matched. The [separate check](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7749168056) records the distinction between repository reproduction and fresh kernel replay.

[LaTeX](../paper/word-transfer.tex) · [PDF](../output/pdf/word-transfer.pdf) · [Build commands](../README.md#build-the-working-paper). The source is a standalone article. It includes the bibliography, all proofs and the linked Lean table. The earlier conditional PDF in the research packet is a historical review input.

With Tectonic 0.17.0, one worker and the pinned epoch, a clean build produced 18 A4 pages with Latin Modern fonts. The original four-page argument is followed by the detailed proof. The 61 internal jumps resolved. All 24 repository file destinations matched their pinned public bytes. The 18 declaration links start on their intended definitions. Eleven other destinations returned HTTP 200. The [1999 DOI](https://doi.org/10.1145/317636.317789) redirected to ACM, which returned HTTP 403 here. [Crossref](https://api.crossref.org/works/10.1145/317636.317789) confirmed the authors, DOI and pages. The linked [manuscript](https://github.com/mietek/et-lang/blob/e43a5a8f8e4a242319d9dc3f3a62d19bbcb863cb/doc/pdf/splawski-1999.pdf) is accessible.

The [first public article](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e04f339c2d695ab5c4d4401e9248e5f1f6f9c3bc) rebuilt byte for byte from a fresh GitHub clone (PDF digest `7336c98cd7b70dee8b13099f36549f41567d477fb146693d86310778daf3677a`). The [referee revisions](../reviews/word-transfer.md#review-of-the-complete-article) preserve the four-page main argument and clarify the appendices. Tectonic 0.17.0 built the revised 19-page article from the single source at the documented epoch with no TeX warnings or bad boxes. All pages were inspected. All 65 internal jumps and 36 external destinations were checked. The 24 repository destinations matched their pinned inputs and all cited Lean line ranges exist. Eleven other sites responded with HTTP 200. The [ICFP 1999 DOI](https://doi.org/10.1145/317636.317789) led to HTTP 403 at ACM. Its metadata and [separately linked manuscript](../sources/icfp99.md) were checked. This is a limit on publisher access.

```text
198cf434a1397c66d5147f7d36f4b3eaeffdb8b98c3c00eee4da2e6ca7af5101  paper/word-transfer.tex
2f8bbc0ca2cc14a1552ffcc1cdc0e6bdcfe6d8ec330f901defa7ca6071f6911c  output/pdf/word-transfer.pdf
```
