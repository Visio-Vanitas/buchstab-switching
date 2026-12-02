#!/bin/bash
# Comparator run for 1+a/ (`OnePlusA`, Lean v4.36.0 + lake comparator + leanchecker-paranoid + nanoda_bin).
# Output goes to comparator_output.txt.
set -u
cd "$(dirname "$0")/.."; R=$PWD
export PATH="$HOME/.elan/bin:$PATH" LEAN_ABORT_ON_PANIC=1
O="$R/comparator_output.txt"
log(){ echo "$@" | tee -a "$O"; }
run(){ log "\$ $*"; "$@" >> "$O" 2>&1; r=$?; log "[exit $r]"; return $r; }
: > "$O"; mkdir -p .lake .lake/comparator
log "== toolchain"; run lean --version || exit 1; run lake --version || exit 1
log "== build OnePlusA"; run lake build OnePlusA || exit 1
log "== zero-sorry / zero-axiom source grep"; run grep -rnE "\bsorry\b|\baxiom\b|native_decide" OnePlusA/ OnePlusA.lean AxiomsCheckOnePlusA.lean; rc=$?; if [ "$rc" -ne 1 ]; then log "ERROR: forbidden token found"; exit 1; fi
log "== axioms check"; run lake env lean AxiomsCheckOnePlusA.lean || exit 1
T="$R/.lake/exp"; mkdir -p "$T"
R_HOST="$R"
T_HOST="$T"
COMP_HOST="$PWD/.lake/comparator"
P="$(lean --print-prefix)/bin"
cp OnePlusA/Core/Defs.lean comparator/ChallengeOnePlusACoreDefs.lean
cp OnePlusA/Dispersion/Defs.lean comparator/ChallengeOnePlusADispDefs.lean
cp OnePlusA/Audit/Defs.lean comparator/ChallengeOnePlusAAuditDefs.lean
cp OnePlusA/Certificates/Types.lean comparator/ChallengeOnePlusATypes.lean
sed 's/import OnePlusA.Certificates.Types/import ChallengeOnePlusATypes/' OnePlusA/Certificates/Data.lean > comparator/ChallengeOnePlusAData.lean
sed 's/import OnePlusA.Core.Defs/import ChallengeOnePlusACoreDefs/; s/import OnePlusA.Dispersion.Defs/import ChallengeOnePlusADispDefs/' OnePlusA/External/Premises.lean > comparator/ChallengeOnePlusAPremises.lean
for m in ChallengeOnePlusACoreDefs ChallengeOnePlusADispDefs ChallengeOnePlusAAuditDefs ChallengeOnePlusATypes ChallengeOnePlusAData ChallengeOnePlusAPremises ChallengeOnePlusAReduction; do
  run env LEAN_PATH="$COMP_HOST" lake env lean -Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false --root=comparator -o ".lake/comparator/$m.olean" "comparator/$m.lean" || exit 1
done
ulimit -s hard 2>/dev/null || true
run bash -c "LEAN_PATH='$COMP_HOST' lake env leanexport ChallengeOnePlusAReduction -- \$(tr -d '\r' < comparator/reduction-export-targets.txt) > '$T/red-challenge.export'" || exit 1
run bash -c "lake env leanexport OnePlusA -- \$(tr -d '\r' < comparator/reduction-export-targets.txt) > '$T/red-solution.export'" || exit 1
SHA_TOOL=$(command -v sha256sum || echo "shasum -a 256")
log "sha256: $($SHA_TOOL "$T/red-challenge.export" | cut -d' ' -f1) red-challenge.export; $($SHA_TOOL "$T/red-solution.export" | cut -d' ' -f1) red-solution.export"
log "external kernels available: $(ls "$P" | grep -E 'leanchecker|nanoda' | tr '\n' ' ')"
cp "$R/comparator/reduction.json" "$T/reduction.runtime.json"
rm -rf "$T/j2" "$T/j3"
mkdir -p "$T/j2" && (cd "$T/j2" && PATH="$P:$PATH" run lake comparator --inadvisably-no-sandbox --config "$T_HOST/reduction.runtime.json" --challenge-from-export "$T_HOST/red-challenge.export" --solution-from-export "$T_HOST/red-solution.export") || exit 1
log "== rehearsal: self-challenge (must reject sorryAx)"
if mkdir -p "$T/j3" && (cd "$T/j3" && PATH="$P:$PATH" run lake comparator --inadvisably-no-sandbox --config "$T_HOST/reduction.runtime.json" --challenge-from-export "$T_HOST/red-challenge.export" --solution-from-export "$T_HOST/red-challenge.export"); then
  log "ERROR: self-challenge unexpectedly accepted"
  exit 1
fi
log "== DONE"
