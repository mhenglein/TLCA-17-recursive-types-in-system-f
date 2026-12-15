#!/bin/bash
# Run from a clone containing the pinned commit. No writes to this checkout.
set -euo pipefail
cd "$(dirname "$0")"
base=8d16281293f59523da3f0012b9b4bb73c59ddb6a
out=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-17-check117.XXXXXXXX")
printf 'Scratch directory %s\n' "$out"
mkdir "$out/base"
git -C ../.. archive "$base" formal experiments | tar -xf - -C "$out/base"
python3.12 - "$out" <<'PY'
import hashlib, sys
from pathlib import Path
out = Path(sys.argv[1])
for row in Path('inputs.sha256').read_text().splitlines():
    digest, file = row.split(None, 1)
    target = out / file
    if target.suffix in ('.lean', '.tex'):
        lines = Path(file).with_suffix('.md').read_bytes()
        start = b'````lean\n' if target.suffix == '.lean' else b'````latex\n'
        _, marker, body = lines.partition(start)
        if not marker or not body.endswith(b'\n````\n'):
            raise ValueError(file)
        data = body[:-6]
    else:
        data = Path('replay-package.sh' if file == 'check.sh' else file).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError('SHA-256 mismatch for ' + file)
    target.parent.mkdir(exist_ok=True, parents=True)
    target.write_bytes(data)
print('Verified all 19 inputs including the supplied PDF and editable source.')
PY
cd "$out"
nice -n 10 bash check.sh
grep -F 'Cut17.TraceChains' logs/audit.log
grep -F "'Cut17.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/audit.log
echo 'Conditional replay only. TraceChains is a hypothesis.'
