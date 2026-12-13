#!/bin/bash
# Scoped source replay without Lake outputs. Run with the repository's Lean.
set -euo pipefail
cd "$(dirname "$0")/../../formal"
{
  cat FrontierResearch/SystemF.lean
  for file in Split Stream/Case Stream/Programs Stream/Split OpenResidual/Case OpenResidual/Bridge; do
    # Only the unrelated final propositional lemma uses the Truth import.
    if [[ "$file" == Stream/Case ]]; then
      sed -e '/^import /d' -e '/^\/-- Every such box is false/,$d' FrontierResearch/Stream/Case.lean
      echo 'end F17.Stream'
    else
      sed '/^import /d' "FrontierResearch/$file.lean"
    fi
    echo
  done
  for decl in zeroTyped succTyped predTyped chooseTyped predSucc first next atO samePosition boxSplit; do
    echo "#print axioms F17.OpenResidual.$decl"
  done
} | lean -j1 -M 1100 --stdin
