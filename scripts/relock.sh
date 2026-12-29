#!/usr/bin/env bash
# Rewrite the statement lock. A deliberate, separate step: the gate never does it.
# Changed or removed lines then need the owner's sign-off in docs/ladder/lock-approvals.md.
set -eu
WORKSPACE="$(git rev-parse --show-toplevel)"
cd "$WORKSPACE/theory"
find . -name "._*" -not -path "./.lake/*" -delete 2>/dev/null || true
BUILD_LOG="$(mktemp -t axiom-gate-build.XXXXXX)"
trap 'rm -f "$BUILD_LOG"' EXIT
lake build > "$BUILD_LOG" 2>&1 || { tail -40 "$BUILD_LOG"; exit 1; }
python3 "$WORKSPACE/scripts/gate/gate.py" relock "$BUILD_LOG"
