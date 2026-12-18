#!/usr/bin/env bash
# Build and audit the Baker-conditional zero exclusion for New Hard.
# Requires Lean 4.34.1 on PATH (no Mathlib). Usage: bash build.sh
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/.."
AUDIT="$SRC/exceptional_primes/lean_audit_20261216"
B="$(mktemp -d)"
cp "$AUDIT"/ZeroPhase.lean "$AUDIT"/OrbitFormula.lean "$AUDIT"/BinaryOrbit.lean "$B"/
# The abc chain lives in namespace GlobalSeparation, which clashes with the
# binary chain; build an identical copy under namespace AbcSide.
for f in GlobalSeparation UpperRoutesCore ConditionalUpperCore EffectiveABCOrbitCore HardABCBridge; do
  sed -e 's/GlobalSeparation/AbcSide/g' \
      -e 's/^import UpperRoutesCore/import AbcUpperRoutesCore/' \
      -e 's/^import ConditionalUpperCore/import AbcConditionalUpperCore/' \
      -e 's/^import EffectiveABCOrbitCore/import AbcEffectiveABCOrbitCore/' \
      -e 's/^import AbcSide$/import AbcGlobalSeparation/' \
      "$SRC/$f.lean" > "$B/Abc$f.lean"
done
cp "$HERE"/LowerBound257.lean "$HERE"/BakerConditional.lean "$HERE"/DescentStep.lean "$B"/
cd "$B"
export LEAN_PATH="$B"
for m in ZeroPhase OrbitFormula BinaryOrbit LowerBound257 AbcGlobalSeparation AbcUpperRoutesCore \
         AbcConditionalUpperCore AbcEffectiveABCOrbitCore AbcHardABCBridge BakerConditional DescentStep; do
  s=$(date +%s)
  lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { echo "FAIL $m"; cat "$m.log"; exit 1; }
  echo "PASS $m ($(( $(date +%s)-s ))s)"
done
echo "--- axioms ---"
grep -h "depends on axioms\|does not depend" LowerBound257.log BakerConditional.log DescentStep.log
