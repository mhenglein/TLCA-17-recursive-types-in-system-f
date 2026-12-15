#!/bin/bash
set -eu
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/cert:$PWD/base/formal/.lake/build/lib/lean"
cd cert
for n in "$@"; do
  lean -j1 -DwarningAsError=true -o "$n.olean" "$n.lean" >"../$n.out" 2>&1 || { head -55 "../$n.out"; exit 1; }
  tail -4 "../$n.out"
done
