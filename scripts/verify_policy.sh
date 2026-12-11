#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

run_in_verify() {
  if command -v charon >/dev/null 2>&1 && command -v aeneas >/dev/null 2>&1 && command -v lake >/dev/null 2>&1; then
    bash -euo pipefail -c "$1"
  else
    nix develop --accept-flake-config "$ROOT#verify" --command bash -euo pipefail -c "$1"
  fi
}

run_in_verify '
mkdir -p target/aeneas
charon cargo --preset=aeneas --dest-file target/aeneas/virtuoso_policy.llbc -- --manifest-path crates/virtuoso-policy/Cargo.toml
aeneas -backend lean -dest target/aeneas target/aeneas/virtuoso_policy.llbc
if grep -n "^axiom " target/aeneas/VirtuosoPolicy.lean; then
  echo "ERROR: extracted Lean contains unknown external axioms" >&2
  exit 1
fi
lake build VirtuosoPolicy Properties Proofs
lake build Properties.Audit
AUDIT_OUT=$(lake env lean properties/Properties/Audit.lean 2>&1)
echo "$AUDIT_OUT"
python3 - "$AUDIT_OUT" <<'\''PY'\''
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = re.findall(r"^'\''([^'\'']+)'\'' depends on axioms: \[([^\]]*)\]$", out, re.M)
no_ax = re.findall(r"^'\''([^'\'']+)'\'' does not depend on any axioms$", out, re.M)
if len(lines) + len(no_ax) < 19:
    print(f"ERROR: expected 19 audited theorems, found {len(lines) + len(no_ax)}", file=sys.stderr)
    sys.exit(1)
for name, axs in lines:
    used = {a.strip() for a in axs.split(",") if a.strip()}
    bad = used - allowed
    if bad:
        print(f"ERROR: {name} uses disallowed axioms: {sorted(bad)}", file=sys.stderr)
        sys.exit(1)
print(f"AXIOM_AUDIT=CLEAN ({len(lines) + len(no_ax)} theorems)")
PY
'

if [ -f "$ROOT/scripts/law_check.py" ]; then python3 "$ROOT/scripts/law_check.py"; fi
