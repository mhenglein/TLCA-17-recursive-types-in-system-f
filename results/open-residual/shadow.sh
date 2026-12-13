#!/bin/bash
# Single process replay of the actual transitive sources, with no Lake outputs.
set -euo pipefail
cd "$(dirname "$0")/../../formal"
python3.12 - <<'PY' | lean -j1 -M 1100 --stdin
from pathlib import Path
seen = set()
def visit(module):
    if module in seen:
        return
    seen.add(module)
    lines = Path(module.replace(".", "/") + ".lean").read_text().splitlines()
    for line in lines:
        if line.startswith("import "):
            visit(line.split()[1])
    print("section")
    print("\n".join(line for line in lines if not line.startswith("import ")))
    print("end")
visit("FrontierResearch.OpenResidual.Shadow")
for name in ("shape", "passesData", "atCarrier", "accessible", "noTrace"):
    print("#print axioms F17.OpenResidual.Shadow." + name)
PY
