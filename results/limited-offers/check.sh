#!/bin/sh
# Use a fresh clone for an independent build. No shared import changes.
set -eu
cd "$(dirname "$0")/../../formal"
export LEAN_NUM_THREADS=2
lean --version
module=FrontierResearch.LimitedOffers.Result
lake build "$module"
lake env lean ../results/limited-offers/Audit.lean
lake env leanchecker --fresh "$module"
echo "Fresh kernel replay passed for $module and imports."
