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
print('Verified all inputs including the supplied PDF and editable source.')
PY
if [[ ${1:-} == --unpack ]]; then exit 0; fi
cd "$out"
export LEAN_NUM_THREADS=1
nice -n 10 bash check.sh
grep -F 'Cut17.TraceChains' Audit.out
grep -F "'Cut17.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" Audit.out
(cd base/formal && nice -n 10 lake build FrontierResearch.Erase) >logs/erase.log
nice -n 10 bash run.sh SupportSplit Tied Numbered NumberedTree Choose CheckTree Sides Forest AllPasses Shadow Ages Odd SuffixTests Routes Components TwoDemands Written Endpoint Projection Region Node Length Paint Descent Boundary Parameter Shared BranchAudit >logs/support.log
export LEAN_PATH="$PWD/cert:$PWD/base/formal/.lake/build/lib/lean"
(cd cert && "$(lean --print-prefix)/bin/leanchecker" --fresh -v BranchAudit) >logs/kernelTree.log 2>&1
cat Tied.out Numbered.out NumberedTree.out
for decl in CheckTree.leaf Cut17.Numbered.Shadow.{recover,suffix,oddPass,fromEquation,Test.valid,Test.identityControl,actualRange,togetherAt,noJoin,findPart,directed,strictPart,Check.checked,conclude,simultaneous,projectedStrict,extendRegion,nextRoot,follow,lengthAt,fullLength,ownedVisit,Stop.paint,belowReady,selectRoot,transferWord,transferAll,routeGoal,noRetraction,noLaw,Exercise.failInverse,Exercise.failRule,Exercise.selfControl,Parameter.noParameter,Parameter.noSharedLaw,Parameter.bothTyped} Cut17.Numbered.{fromRaw,onePass,nextPass,Test.nonzero,sufficient,uniqueBirth,propagate,allPasses}; do
  grep -Fx "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" BranchAudit.out
done
grep -Fx "'Cut17.Numbered.Shadow.Check.separate' depends on axioms: [propext]" BranchAudit.out
grep -Fx "'Cut17.Numbered.Shadow.signature' does not depend on any axioms" BranchAudit.out
for control in tried reverse; do
  grep -Fx "'Cut17.Numbered.Shadow.Exercise.$control' depends on axioms: [propext, Quot.sound]" BranchAudit.out
done
grep -Fx "'Cut17.Numbered.Shadow.Parameter.peel' depends on axioms: [propext, Quot.sound]" BranchAudit.out
grep -Fx "'Cut17.Numbered.Shadow.Parameter.identityOK' depends on axioms: [propext]" BranchAudit.out
tail -3 logs/kernelTree.log
grep -A9 '^Cut17.Numbered.Shadow.noRetraction ' BranchAudit.out
grep -A11 '^Cut17.Numbered.Shadow.Parameter.noParameter ' BranchAudit.out
echo 'Draft. The direct proof establishes RouteGoal, noRetraction and noLaw. The separate TraceChains, OneChain and Numbered.Needed are unused as premises and remain open.'
