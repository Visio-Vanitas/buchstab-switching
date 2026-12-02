#!/bin/bash
# v3.0 phase B: delete the k2 modules made dead by ChenRay (cells above log N = 200).
# Usage (from k2/):  scripts/v3_prune.sh            # dry run: print lists and counts
#                    scripts/v3_prune.sh --apply    # git rm the dead modules
# Preconditions for --apply:
#   1. ChenRay/Ray/Assembly/Segs.lean exists (all 45 segments), AllEvenChenRay builds (phase A).
#   2. The 19 edit-set aggregators listed by v3_prune_plan.py are trimmed to chunks 01..14
#      (allChunksTo3685 -> chunksTo14, cover [4283/100, 204]); rerun the plan afterwards, the
#      edit set must then be empty.
#   3. BuchstabSwitchingK2/AllEvenAssembly, AllEvenOnePlusTwo, FiniteSlabTheorem and
#      AllEvenChenRay are switched to the 14-chunk theorems.
# Coarse* and TailPureGRH/** are kept (needed on [3684, 57600] and above 10^25000).
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=$(mktemp -d)
python3 scripts/v3_prune_plan.py --write-lists "$OUT"
echo "lists in $OUT: v3_delete.txt ($(wc -l < $OUT/v3_delete.txt) files), v3_edit.txt ($(wc -l < $OUT/v3_edit.txt) files)"
if [ "${1:-}" = "--apply" ]; then
  if [ -s "$OUT/v3_edit.txt" ]; then
    echo "refusing: edit set not empty, trim the aggregators first"; exit 1
  fi
  xargs git rm -q < "$OUT/v3_delete.txt"
  echo "removed. Now: full build on the release machine + AxiomsCheckK2."
fi
