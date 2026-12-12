#!/bin/bash
# Extract every LeanInterp declaration to ui/data/raw_decls.json.
# Run from the repository root (or a worktree root) after `lake build`.
# The extractor imports the whole library, so it holds one of the shared build slots
# (the same slots as worktree/build-slot.sh) when that folder exists.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
mkdir -p ui/data
run() { lake env lean --run ui/scripts/ExtractDecls.lean ui/data/raw_decls.json; }
SLOTS="$(cd "$ROOT/.." 2>/dev/null && pwd)/.build-slots"
if [ -f "$ROOT/../build-slot.sh" ]; then
  mkdir -p "$SLOTS"
  while :; do
    for i in 1 2 3; do
      if mkdir "$SLOTS/slot$i" 2>/dev/null; then
        echo $$ > "$SLOTS/slot$i/pid"; trap 'rm -rf "$SLOTS/slot'$i'"' EXIT
        run; exit $?
      fi
      p=$(cat "$SLOTS/slot$i/pid" 2>/dev/null || true)
      [ -n "$p" ] && ! kill -0 "$p" 2>/dev/null && rm -rf "$SLOTS/slot$i"
    done
    sleep 20
  done
else
  run
fi
