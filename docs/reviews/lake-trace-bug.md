# Lake: one `requiresModuleSystem` warning doubles per import level and crashes `lake build` with "Stack overflow detected" at depth 23

DRAFT. Not filed. This bug is already reported as
[leanprover/lean4#16716](https://github.com/leanprover/lean4/issues/16716) (open), and
[leanprover/lean4#17026](https://github.com/leanprover/lean4/pull/17026) (open, not merged) proposes
a fix. The issue says the stack overflow was not reproduced with its minimal example. The report
below reproduces the crash without Mathlib, so it is best posted as a comment on #16716 rather than
as a new issue.

## Description

A non-module file that imports a library with `requiresModuleSystem = true` gets one Lake warning.
That warning is copied into the `.trace` file of every module that imports the file, directly or
transitively. In a linear import chain the number of copies doubles at each level. The module at
depth k holds 2^k - 2 copies. At depth 23 the trace would hold about 8.4 million copies, and `lake`
aborts with `Stack overflow detected. Aborting.` (exit code 134) while it writes that trace.

The crash is in the `lake` process, not in `lean`. The `.olean` of the crashing module is written.
The stack of the crashed thread, from the macOS crash report:

```
Std.Format.spaceUptoLine            (8 frames shown, recursive)
Std.Format.spaceUptoLine'
Std.Format.pushGroup
Std.Format.be
Std.Format.pretty
Lake.BuildMetadata.writeFile
Lake.buildAction
Lake.Module.buildLean
Lake.Module.recBuildElabArts (lambda)
Lake.Job.mapM (lambda)
lean_io_bind_task_fn
task_manager::run_task
```

Compiler and linter warnings do not show this. A chain of 61 modules whose first module has an
unused-variable warning builds, and only that module's trace holds the warning. Only the warning
that Lake logs itself, in `fetchImportInfo`, is copied.

## Versions

- `lean --version`: `Lean (version 4.37.0-rc2, arm64-apple-darwin24.6.0, commit 97c12b4b3a30da846df0acb6ea9bedffa21428ea, Release)`
- `lake --version`: `Lake version 5.0.0-src+97c12b4 (Lean version 4.37.0-rc2)`
- macOS 27.0.1 (26A434), arm64.
- No newer release exists: v4.37.0-rc2 is the newest release, and #17026 is not merged. Nightlies
  newer than rc2 exist but were not tested, and no other toolchain was tested.

## Reproduction

No dependencies. The chain is `Repro.M0 <- Repro.M1 <- ... <- Repro.MN`, and the root `Repro`
imports `Repro.MN`. Only `Repro.M0` triggers a warning: it has no `module` header and imports
`Base`, whose library sets `requiresModuleSystem = true`.

```bash
#!/usr/bin/env bash
# Linear import chain Repro.M0 <- Repro.M1 <- ... <- Repro.MN, no dependencies.
# Only M0 triggers a warning: it lacks a `module` header and imports `Base`,
# whose library sets `requiresModuleSystem = true`.
set -u
N=${N:-24}
mkdir lake-trace-repro && cd lake-trace-repro || exit 1
echo 'leanprover/lean4:v4.37.0-rc2' > lean-toolchain
cat > lakefile.toml <<'EOF'
name = "repro"
defaultTargets = ["Repro"]

[[lean_lib]]
name = "Repro"

[[lean_lib]]
name = "Base"
requiresModuleSystem = true
EOF
printf 'module\n\npublic def base : Nat := 0\n' > Base.lean
mkdir Repro
printf 'import Base\ndef m0 : Nat := 0\n' > Repro/M0.lean
for i in $(seq 1 "$N"); do
  printf 'import Repro.M%d\ndef m%d : Nat := %d\n' $((i - 1)) "$i" "$i" > "Repro/M$i.lean"
done
echo "import Repro.M$N" > Repro.lean

# The build log grows to about 2.4 GB at N=24, so keep it out of the terminal.
lake build > build.log 2>&1
echo "lake build exit code: $?"
tail -n 1 build.log
ls -l build.log
for i in $(seq 0 "$N"); do
  f=.lake/build/lib/lean/Repro/M$i.trace
  if [ -f "$f" ]; then
    echo "M$i: $(wc -c < "$f") bytes, $(grep -o 'missing `module` header' "$f" | wc -l) copies"
  fi
done
```

The build takes about 30 seconds and needs about 4 GB of free disk for the traces and the log.

## Expected behaviour

`Repro/M0.lean` gets one warning, printed for `M0` only. The traces of the other modules do not
contain it. Every trace stays at about 2 KB. The build succeeds at any depth.

## Actual behaviour

With `N=24`: `lake build exit code: 134`, last line `Stack overflow detected. Aborting.` The crash
comes while Lake writes the trace of `Repro.M23`. Its `.olean` exists and its `.trace` does not.

The depth of the crash does not depend on `N`:

| N | modules in chain (with root) | result |
|---|---|---|
| 21 | 23 | builds, exit 0; root `Repro.trace` is 553,649,795 bytes |
| 22 | 24 | exit 134 while writing the root `Repro` trace (depth 23) |
| 24 | 26 | exit 134 while writing `Repro.M23` |

Trace of `Repro.M<k>` in the `N=24` run. The copy count is exactly 2^k - 2 for k >= 1. Each copy
adds about 132 bytes. Byte counts depend on the length of the project path, because each trace
stores the `lean` command line. A re-run elsewhere gives different bytes but the same copy counts.

| k | trace bytes | copies of the warning |
|---|---|---|
| 0 | 1,928 | 0 |
| 1 | 1,936 | 0 |
| 2 | 2,200 | 2 |
| 3 | 2,728 | 6 |
| 4 | 3,784 | 14 |
| 5 | 5,896 | 30 |
| 6 | 10,120 | 62 |
| 7 | 18,568 | 126 |
| 8 | 35,464 | 254 |
| 9 | 69,256 | 510 |
| 10 | 136,847 | 1,022 |
| 11 | 272,017 | 2,046 |
| 12 | 542,353 | 4,094 |
| 13 | 1,083,025 | 8,190 |
| 14 | 2,164,369 | 16,382 |
| 15 | 4,327,057 | 32,766 |
| 16 | 8,652,433 | 65,534 |
| 17 | 17,303,185 | 131,070 |
| 18 | 34,604,689 | 262,142 |
| 19 | 69,207,697 | 524,286 |
| 20 | 138,413,713 | 1,048,574 |
| 21 | 276,825,745 | 2,097,150 |
| 22 | 553,649,809 | 4,194,302 |
| 23 | none written (crash) | would be 8,388,606 |

The console shows the same growth. The `N=24` build log is 2,441,082,005 bytes, almost all of it
copies of the one warning. A no-op `lake build` replays the logs stored in the traces: with `N=12`,
both the first build and an immediate rebuild print the warning 49,122 times.

Controls, each with a chain of 31 modules unless stated:

| variant | result |
|---|---|
| no warning anywhere | builds; every trace is about 1.8 KB |
| `M0` warns, `allowNonModules = true` on `Repro` | builds; no warning printed; every trace is about 1.8 KB |
| `M0` has an unused-variable linter warning instead (61 modules) | builds; only `M0.trace` holds the warning (1 copy); other traces about 1.8 KB |
| `requiresModuleSystem = true` on `Repro` itself, 13 modules | every `Mi` with i >= 1 warns; `M12.trace` is 539,332 bytes with 4,072 copies |
| the same with `allowNonModules = true` on `Repro` | builds; no warning; every trace is about 1.8 KB |
| plain project, a non-module file imports `Std` and `Lean` | no warning |

## Cause

This agrees with #16716 and the diff of #17026. On v4.37.0-rc2, `fetchImportInfo` in
`Lake/Build/Module.lean` logs the warning inside the `importInfo` job of `M0`. Later jobs read that
job with `.await` (for example in `Module.computeExportInfo` and `Module.computeMetaExportInfo`),
which copies its log into their own. The trace of `M1` records its imports twice, as
`Repro.M0 transitive imports (legacy)` and `Repro.M0:importAllArts`, so each level appears to
receive the inherited log on two paths. The log is then stored in the `"log"` field of the trace.
`BuildMetadata.writeFile` pretty-prints that JSON with `Std.Format.pretty`, which overflows the stack
on a log of about 8 million entries.

## Workaround

Set `allowNonModules = true` on the importing library or package, or add a `module` header to the
importing files. Either removes the warning, and the traces stay small.

## Related

- [leanprover/lean4#16716](https://github.com/leanprover/lean4/issues/16716), open, P-medium: the
  same bug, with a diamond-shaped reproduction (about 4x per level). The stack overflow was seen in
  a real project but not reproduced there.
- [leanprover/lean4#17026](https://github.com/leanprover/lean4/pull/17026), open: "fix: lake: do
  not copy import logs into the logs of importers". Closes #16716. Not in any release.
- [leanprover/lean4#13646](https://github.com/leanprover/lean4/pull/13646) added
  `requiresModuleSystem`; [#14083](https://github.com/leanprover/lean4/pull/14083) added the TOML
  keys.
- Mathlib sets `requiresModuleSystem := true`, so any downstream project of non-module files on top
  of Mathlib meets this. In a downstream project, every file got the warning and `lake build`
  crashed once a local import chain reached about 18 to 23 modules (from that project's own build
  notes, not re-measured here).

A suggested comment for #16716 adds: the linear-chain reproduction above, the exact 2^k - 2 law, the
crash depth, and the crash stack in `Lake.BuildMetadata.writeFile`. A regression check for #17026
could run this script with `N=24` and expect exit 0 and small traces.
