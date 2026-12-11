#!/usr/bin/env bash
# Generate a Lake project with a linear import chain Repro.M0 <- Repro.M1 <- ... <- Repro.MN,
# where each Mi imports M(i-1). No dependencies (no Mathlib).
#
# Usage: repro.sh DIR N [WARN] [ALLOW]
#   DIR    project directory to create (must not exist yet)
#   N      index of the last module (the chain has N+1 modules)
#   WARN   lake0   : only M0 gets a Lake warning. M0 (no `module` header) imports `Base`, a
#                    module-system file in a library with `requiresModuleSystem = true`.
#                    Lake logs "missing `module` header ..." for M0 only. (default)
#          lakeall : `requiresModuleSystem = true` on the Repro library itself, so Lake logs
#                    the same warning for every Mi with i >= 1.
#          lint0   : only M0 gets a compiler warning (unused variable linter).
#          none    : no warnings at all.
#   ALLOW  1 to add `allowNonModules = true` to the Repro library (default 0)
# Env: TOOLCHAIN (default leanprover/lean4:v4.37.0-rc2)
#
# Then:  cd DIR && lake build
# Trace files: .lake/build/lib/lean/Repro/M<i>.trace
#   for i in $(seq 0 N); do f=.lake/build/lib/lean/Repro/M$i.trace
#     echo "M$i $(wc -c < $f) $(grep -o 'missing `module` header' $f | wc -l)"; done
set -euo pipefail
DIR=${1:?DIR}
N=${2:?N}
WARN=${3:-lake0}
ALLOW=${4:-0}
TOOLCHAIN=${TOOLCHAIN:-leanprover/lean4:v4.37.0-rc2}

if [ -e "$DIR" ]; then echo "refusing: $DIR exists" >&2; exit 1; fi
mkdir -p "$DIR/Repro"
cd "$DIR"
echo "$TOOLCHAIN" > lean-toolchain

{
  echo 'name = "repro"'
  echo 'defaultTargets = ["Repro"]'
  echo
  echo '[[lean_lib]]'
  echo 'name = "Repro"'
  if [ "$WARN" = lakeall ]; then echo 'requiresModuleSystem = true'; fi
  if [ "$ALLOW" = 1 ]; then echo 'allowNonModules = true'; fi
  if [ "$WARN" = lake0 ]; then
    echo
    echo '[[lean_lib]]'
    echo 'name = "Base"'
    echo 'requiresModuleSystem = true'
  fi
} > lakefile.toml

if [ "$WARN" = lake0 ]; then
  printf 'module\n\npublic def base : Nat := 0\n' > Base.lean
fi

for i in $(seq 0 "$N"); do
  {
    if [ "$i" -gt 0 ]; then echo "import Repro.M$((i - 1))"; fi
    if [ "$i" = 0 ] && [ "$WARN" = lake0 ]; then echo "import Base"; fi
    if [ "$i" = 0 ] && [ "$WARN" = lint0 ]; then
      echo "def m$i (reproUnusedArg : Nat) : Nat := 0"
    else
      echo "def m$i : Nat := $i"
    fi
  } > "Repro/M$i.lean"
done
echo "import Repro.M$N" > Repro.lean
echo "generated $DIR: modules M0..M$N, warn=$WARN, allowNonModules=$ALLOW, $TOOLCHAIN"
