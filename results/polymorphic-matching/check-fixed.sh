#!/bin/bash
set -euo pipefail
# Run from the repository root with the pinned #62 Git object available.
pin=202f630ccd23d90bad70c5cc34a4f724388ec625
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git archive "$pin" formal/FrontierResearch/FiniteSpecialisation/{Check,Reader}.lean | tar -x -C "$tmp"
cp formal/{lakefile.toml,lake-manifest.json,lean-toolchain} "$tmp/formal/"
cp formal/FrontierResearch/{SystemF,Split,Erase,Pure,Model}.lean "$tmp/formal/FrontierResearch/"
dest="$tmp/formal/FrontierResearch/PolymorphicMatching"
mkdir -p "$dest"
cp formal/FrontierResearch/PolymorphicMatching/{Paths,Orbit}.lean results/polymorphic-matching/Fixed.lean "$dest/"
cd "$tmp/formal"
target=FrontierResearch.PolymorphicMatching.Fixed
lake build "$target"
cat > Audit.lean <<'LEAN'
import FrontierResearch.PolymorphicMatching.Fixed
open F17.Paths
#print axioms antichain
#print axioms Fixed.openReader
#print axioms Fixed.witness
#print axioms Fixed.programs
#print axioms Fixed.growth
#print axioms Fixed.infinite
LEAN
lake env lean Audit.lean
lake env leanchecker --fresh "$target"
echo 'Fixed carrier replay PASS'
