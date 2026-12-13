#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../formal"
{
  for file in SystemF Split OpenResidual/Case OpenResidual/Observed; do
    sed '/^import /d' "FrontierResearch/$file.lean"
    echo
  done
  for name in cTyped rTyped leftTyped rightTyped compute; do
    echo "#print axioms F17.OpenResidual.Observed.$name"
  done
} | lean -j1 -M 1100 --stdin
