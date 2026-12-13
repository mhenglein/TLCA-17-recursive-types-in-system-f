#!/bin/sh
# Run from any directory with the pinned Lean distribution on PATH.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 scripts/check_formal.py
cd formal
lake env leanchecker --fresh FrontierResearch
echo 'Fresh replay of the root and all imports passed.'
