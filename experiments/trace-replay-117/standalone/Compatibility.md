# Compatibility with the independent occurrence proof

15 December 2026 · [#117 handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7747747504) · [direct proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/92963d9203e7d84acc0152be6a7332f9d7d183dd) · [independent proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c3c9db4eb8b59d89820c38726d650d933cabae38)

The portable argument has no dependency on the independent occurrence proof. This test asks whether its stronger occurrence guarantee applies at the actual `Stop.run` of the direct argument. It does. `Colour117.fromRawJoint` accepts every supplied answer on the starting input. The first test below uses the one from the direct proof with no change of stack. The second asks whether a later alias under a private universal can be treated as old when a comparison restarts. The `previous` case of [Rebase](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/c3c9db4eb8b59d89820c38726d650d933cabae38/experiments/colour-occurrence/Rebase.md) requires both the reception and the name to predate the cut. No claim is made that the two routes pick identical intermediate existential witnesses.

## Recheck

Use a clone containing both revisions. From the root run [the historical package](../check.sh) first and set `PACKET` to the resulting scratch directory containing `cert/BranchAudit.olean`. This uses the full input names, including `R2Split`. The smaller portable checker intentionally omits them. Run the following block in Bash, still at the repository root. It reads the other branch as data and leaves the checkout unchanged.

```sh
set -eu
: "${PACKET:?set PACKET to the package check directory}"
test -f "$PACKET/cert/BranchAudit.olean"
work=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-17-joint.XXXXXXXX")
echo "$work"
python3.12 -B - "$work" <<'PY'
import ast
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

out = Path(sys.argv[1])
revision = "c3c9db4eb8b59d89820c38726d650d933cabae38"

def read(name):
    path = f"{revision}:experiments/colour-occurrence/{name}"
    return subprocess.check_output(["git", "show", path]).decode()

def block(text):
    return text.split(chr(96)*4 + "lean\n", 1)[1].split(chr(96)*4, 1)[0]

tree = ast.parse(read("check.py"))
def entries(name):
    return next(ast.literal_eval(n.value.func.value).split() for n in tree.body
                if isinstance(n, ast.Assign) and n.targets[0].id == name)

packet = ["import BranchAudit"]
loaded = set("BaseA BaseB BaseC BaseD BaseE".split())
for name in entries("STAGES"):
    text = block(read(name + ".md"))
    if not set(re.findall(r"^import (.+)$", text, re.M)) <= loaded:
        raise ValueError(name)
    loaded.add(name)
    packet.append(re.sub(r"^import [^\n]+\n", "", text, flags=re.M))
tail = block(Path("experiments/trace-replay-117/standalone/Compatibility.md").read_text())
audit = "\n".join("#print axioms Colour117." + n for n in entries("AXIOMS"))
data = ("\n\n".join(packet) + "\n\n" + tail + "\n" + audit + "\n").encode()
if sha256(data).hexdigest() != "84afb9d7c39c065eb87fd6947318811654bab6e0435e51ca6a0953367ee13c24":
    raise ValueError("Unexpected joint input")
(out / "Joint.lean").write_bytes(data)
PY
export LEAN_NUM_THREADS=1 LEAN_PATH="$work:$PACKET/cert:$PACKET/base/formal/.lake/build/lib/lean"
cd "$work"
nice -n 10 lean -j1 -DwarningAsError=true -o Joint.olean Joint.lean >Joint.log
nice -n 10 "$(lean --print-prefix)/bin/leanchecker" --fresh -v Joint
python3.12 -B - <<'PY'
from pathlib import Path
import re

rows = [s for s in Path("Joint.log").read_text().splitlines() if s.startswith("'") and "axioms" in s]
if len(rows) != 85:
    raise ValueError("Expected 85 axiom reports")
for s in rows:
    if s.endswith("does not depend on any axioms"):
        continue
    match = re.fullmatch(r"'.+' depends on axioms: \[(.+)\]", s)
    if not match or not set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(s)
print(*rows[:4], sep="\n")
PY
```

## Test declarations

All 50 inputs compiled together with the historical BranchAudit imports. The 81 occurrence reports and four test and direct reports used only the three permitted axioms. `earlier` used only `propext`. The combined root and dependencies passed fresh kernel replay.

````lean
open F17 FirstPass Cut17.Numbered Colour117 R2Split

theorem inputAtStop {u v : Ty} {e d : Tm} (ok : v.ok 0)
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
    let b : Shadow.Visit v u :=
      ⟨_,_,_,_,_,_,_,_,_,_,Shadow.fromEquation ok he hd raw,Shadow.baseSlots,_,Shadow.emptyMap v⟩
    let pos := leaves d + leaves e
    let cut : From := ⟨⟨1,0⟩,1,[]⟩
    let first := beginPalette v cut [(0,1)]
    ∃ o r, ∀ p : Shadow.Stop b,
      Joint first u [] r (old (s:=base) []) (old (s:=base) r) 0 1 0 1 [] []
        (prime (start u v e d) 0 [])
        ⟨0,o,at0 base u,.cut pos,r,.old r (at0 base u)⟩ [] p.run := by
  obtain ⟨o,r,_,_,_,_,_,_,_,_,_,applyAt⟩ := fromRawJoint ok he hd raw
  exact ⟨o,r,fun p => applyAt p.run⟩

theorem earlier {i j : Nat} {c : Cut} {x : Paint (.all (.arr (.rx i (.ext j)) (.idx 0)))} {q}
    (h : Rebase c x (.old q _)) : i < c.choice ∧ j < c.name := by
  cases h with
  | previous low seen => exact ⟨seen.1.1,low.1⟩

#print axioms inputAtStop
#print axioms earlier
#print axioms Shadow.noRetraction
#print axioms Shadow.noLaw
````
