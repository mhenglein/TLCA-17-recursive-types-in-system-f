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
