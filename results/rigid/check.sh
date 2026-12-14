#!/bin/sh
# Recheck the issue 106 supplements and replay their union with the default library.
set -eu
cd "$(dirname "$0")/../../formal"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
set -- rigid-answer bound-arguments linked-calls rule-tests iterator-h h-levels \
  family-traces family-prices child-requests earlier-choice limited-offers branch-offers package-depth partial-selection church-depth
root=.lake/build/rigid
mkdir -p "$root"
file="$root/RigidCombined.lean"
echo 'import FrontierResearch' > "$file"
for study do
  grep '^import FrontierResearch\.' "../results/$study/Audit.lean" >> "$file"
done
lake build $(awk '{print $2}' "$file")
for study do
  echo "Auditing $study"
  lake env lean "../results/$study/Audit.lean"
done
lake env lean -R "$root" -o .lake/build/lib/lean/RigidCombined.olean "$file"
lake env leanchecker --fresh RigidCombined
echo "Fresh kernel replay passed for RigidCombined and imports."
