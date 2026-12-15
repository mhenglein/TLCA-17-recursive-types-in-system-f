# Verification of the earlier type families

15 December 2026 · [Issue 120](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/120) · [C155](../research/claims/C155.md) · [Review](../reviews/owned-child.md)

From the repository root, or with just the `proof/` directory, run the following with Python 3.12 and Lean 4.33.1 installed.

```sh
python3.12 -B proof/verify.py --guide
```

**PASS.** An isolated copy compiled all 42 modules with one thread and warnings as errors. [GuideAudit](../proof/guide/GuideAudit.lean) imports the unchanged 40-module [core](word-transfer.md) through Audit and the [new proof](../proof/guide/Subformula.lean), which imports Printed. The [checker](../proof/verify.py) checks the two import closures separately and performs one fresh replay from GuideAudit. Audit still matches the original 85 exact lists. The [14 additional declarations](../proof/guide/axioms.txt) depend on propext alone in nine cases, propext and Quot.sound in three cases, and those plus Classical.choice in the two main consequences. No extra axiom or admitted obligation. The full older formal library was **not** rebuilt for this check.

| Input or output | SHA-256 |
| --- | --- |
| [Supplemental module list](../proof/guide/sources.sha256) | `39eda35ee80ab8ffcc5cea2210fdf3c76a6d7a6f97d32e885448474b74e49bd4` |
| [Additional exact lists](../proof/guide/axioms.txt) | `5867ddb3c2f1be9d7a06bbf20341ee22cde007b24b516badc4cb7a1e525f20ca` |
| Core Audit.log | `66d7f737941d2fc3dab56b16601b3d733da3fc31a9c3b583c52e9a9fd1355a76` |
| GuideAudit.log | `7fec2d5735e40036d0825ad84f5850759caae83d625e91edc4f580851e456809` |

**Controls.** Lean checks that the condition holds at Z(I) and fails at P(S) for every closed S, even though S occurs in P(S). In a disposable copy, the checker rejected a changed supplement, a missing root, the reversed module order, an omitted audit row and a simulated extra dependency also added to the expected list. The default mode continued to accept the unchanged 40 core hashes.

## Comparing the types to the earlier library

A separate definitional equality check passed. From the repository root after the command above set `core` to its printed build directory. The following POSIX shell check uses only excerpts of the repository's own files. It reinstates the previous declarations without importing the older development. The source lines were checked against [617c67e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/617c67e800704125c845f316d2b8be34db127f7c).

```sh
run=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-17-definitions.XXXXXXXX")
cp proof/lean-toolchain "$run/"
r=formal/FrontierResearch
{
 printf 'import Subformula\nnamespace Historical\nopen F17\n'
 sed -n '17p' "$r/Split.lean"
 sed -n '10,14p' "$r/Mendler.lean"
 sed -n '6,8p' "$r/FiniteSpecialisation/Relative.lean"
 sed -n '17p' "$r/NestedChoices/Body.lean"
 sed -n '12,14p' "$r/EarlierChoice/Box.lean"
 sed -n '29,30p' "$r/PackageDepth/Body.lean"
 printf 'namespace Reader\n'
 sed -n '4,10p;14,18p' "$r/FiniteSpecialisation/Reader.lean"
 printf 'end Reader\nopen TLCA17.Subformula\n'
 cat <<'LEAN'
example : Guide.P = P := rfl
example : Guide.RAlg = RAlg := rfl
example : Guide.H = T := rfl
example : Guide.F = F := rfl
example : Guide.N = pack := rfl
example : Guide.D = D := rfl
example : Guide.P = Reader.R true := rfl
example : ¬ Below (Reader.T true) (Reader.R true (Reader.T true)) :=
  (Guide.reader (s:=Reader.T true) (by simp [Reader.T, Reader.H, Reader.Q, Reader.R, Reader.a, Ty.liftAt, Ty.ok])).2
example {s} (o : s.ok 0) :
    ¬ Guide.Recovers (T s) s ∧ ¬ Guide.Recovers (F s) s ∧
    ¬ Guide.Recovers (pack s) s ∧ ¬ Guide.Recovers (D s) s :=
  Guide.earlier o
end Historical
LEAN
} > "$run/Old.lean"
cd "$run"
export LEAN_PATH="$core:$PWD" LEAN_NUM_THREADS=1
lean -j1 -DwarningAsError=true Old.lean
```

These equalities compare definitions. They do not replay the older results from which the guide quotes separate conclusions.

## Publication checks

The [older guide](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a634574ae5b5da77e3a46f34c4a0f6419c70485f/paper/current-results.tex) stopped at the universal carrier question. It is now a four-page retrospective with the same credit, earlier tests, all 26 distinct earlier link targets, updated scope and 16 new destinations. The [current PDF](../output/pdf/current-results.pdf) and [single LaTeX source](../paper/current-results.tex) include the applications of word transfer and the older limits. The build command is in the [README](../README.md#build-the-working-paper). On 15 December Tectonic 0.17.0 built the source alone. No missing reference, bad box or TeX warning appeared. I inspected all pages and extracted the verification command from the PDF to check that the two hyphens in `--guide` copy correctly.

The prior three papers were already in the requested layout. I rebuilt them unchanged and also rebuilt the reviewed main article from a fresh clone of [bbc1f20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/bbc1f20863601433cb111c52bf42852dbbdde1ed). All four matched the published files byte for byte. The guide is the only new paper after that revision.

| PDF | Pages | SHA-256 |
| --- | ---: | --- |
| [Word transfer](../output/pdf/word-transfer.pdf) | 19 | `2f8bbc0ca2cc14a1552ffcc1cdc0e6bdcfe6d8ec330f901defa7ca6071f6911c` |
| [Current results](../output/pdf/current-results.pdf) | 4 | `26b76276a72f51d961507ab18e083acdf8b9eff5f85aa78620747523561986c1` |
| [One test](../output/pdf/one-test.pdf) | 90 | `859336278ec410e87ea0edfbc7dff70fd8de115b4bdf8108a31d8484344e6172` |
| [Open retractions](../output/pdf/open-retractions.pdf) | 6 | `522e03daff2183b24805a770511af7bb4acb626d544411a8885b5252c7d46136` |
| [Joint carrier](../output/pdf/joint-carrier.pdf) | 7 | `badc1f574f9336d96b193e49e0649ea5ae2875fb616f85d9f0ea9d27bfce6c7e` |

Across the five PDFs all 161 named internal jumps resolved. Of 414 distinct URLs, 387 repository files matched GitHub tree hashes and line ranges or anchors. Another 25 URLs returned HTTP 200. The ACM redirects for [Bruce and Longo 1985](https://doi.org/10.1145/22145.22175) and [Spławski and Urzyczyn 1999](https://doi.org/10.1145/317636.317789) returned HTTP 403. Both identifiers matched the titles and page spans in Crossref. The paper also links the [checked 1999 manuscript](../sources/icfp99.md).
