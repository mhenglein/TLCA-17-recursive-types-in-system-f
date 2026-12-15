#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
mkdir -p logs
(cd base/formal && lake build FrontierResearch.CarrierAmplification.Full FrontierResearch.Algebra.Typing) >logs/build.log
bash run.sh Traversal Closure Gate Replay Origin Source Chains Suffix Observation Bridge Audit >logs/audit.log
export LEAN_PATH="$PWD/cert:$PWD/base/formal/.lake/build/lib/lean"
(cd cert && lean -j1 -DwarningAsError=true ../evidence/Exact.lean) >logs/exact.log
(cd cert && python3.12 -B ../compare.py ../base) >logs/compare.log
(cd base && python3.12 -B experiments/global-feedback/frontier.py) >logs/frontier.log
(cd base && python3.12 -B experiments/global-feedback/parity.py) >logs/parity.log
(cd cert && "$(lean --print-prefix)/bin/leanchecker" --fresh -v Audit) >logs/replay.log 2>&1
tail -n 3 logs/replay.log
cat logs/compare.log
tail -n 1 logs/parity.log
