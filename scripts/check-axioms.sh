#!/usr/bin/env bash
# Check that no theorem in the project uses classical logic.
#
# Runs `#print axioms` on every theorem in ChaoticComputation/ and fails if any of
# them depends on Classical.choice (the axiom behind excluded middle), or on
# sorryAx (an unfinished proof). propext and Quot.sound are allowed: neither
# gives excluded middle.
#
# Assumes theorem names are written in full (the project uses no `namespace`).
set -euo pipefail
cd "$(dirname "$0")/.."

names=$(grep -rhoE '^theorem [^ ]+' ChaoticComputation | awk '{print $2}' | sort -u)
count=$(printf '%s\n' "$names" | wc -l | tr -d ' ')

tmp="$(mktemp --suffix=.lean)"
trap 'rm -f "$tmp"' EXIT
{
  echo "import ChaoticComputation"
  printf '%s\n' "$names" | sed 's/^/#print axioms /'
} > "$tmp"

lake build >/dev/null
out="$(lake env lean "$tmp" 2>&1)"

bad=$(printf '%s\n' "$out" | grep -nE 'Classical\.choice|sorryAx' || true)
if [ -n "$bad" ]; then
  echo "$out"
  echo
  echo "FAIL: some theorems use classical logic or sorry (see above)." >&2
  exit 1
fi
if printf '%s\n' "$out" | grep -q 'error'; then
  echo "$out"
  echo "FAIL: the audit file did not check cleanly (a theorem name may be wrong)." >&2
  exit 1
fi
echo "OK: $count theorems checked; none use Classical.choice or sorry."
