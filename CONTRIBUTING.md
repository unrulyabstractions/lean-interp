# Contributing

This guide gives the rules every file in the library follows. They keep the library readable to
people who know neither Lean nor the papers, and honest about what is proved.

## Setup

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

The toolchain is pinned in `lean-toolchain` and Mathlib in `lakefile.toml`. Do not run a bare
`lake update`: it moves Mathlib, and every file would need checking again.

## Rules for code

- **No unproved steps on main.** No `sorry`, `admit`, `native_decide` or new `axiom`. A result we
  cannot prove yet is stated as a named `def ... : Prop` and listed as open in `STATUS.md`.
- **Sanity checks.** Every theorem with hypotheses has a small example that meets them. Otherwise
  the theorem could hold only because its hypotheses never do.
- **Claims about papers.** We call a printed result wrong only with a Lean counterexample that
  meets every hypothesis the paper states. We record it in the paper's `STATUS.md`.
- **Shared concepts live once.** A concept used by two papers goes in `LeanInterp/Common/`, which
  imports only Mathlib. When a paper's definition moves there, its old name stays as an `abbrev`
  or a deprecated alias.
- **Bridges.** A theorem relating two papers goes in `LeanInterp/Bridges/<PaperA><PaperB>.lean`,
  with a row in `Bridges/STATUS.md`. A link we cannot prove is listed as an analogy.
- **Reuse Mathlib.** Search Mathlib before defining anything.
- **Zero warnings.** The build runs Mathlib's style linters. Lines stay under 100 characters.
- **Short files.** Split a file before it passes about 450 lines.
- **Imports.** Lake's own module-system warning ("missing `module` header"), which Mathlib's
  `requiresModuleSystem = true` triggers in every non-module file, is copied into the trace of
  every module downstream. The module at depth `k` holds `2^k - 2` copies, and at depth 23 `lake`
  aborts with "Stack overflow detected" while it writes the trace. This is Lake issue
  leanprover/lean4#16716, with an unmerged fix in PR #17026. `allowNonModules = true` in
  `lakefile.toml` removes that warning, so deep chains build. Ordinary compiler and linter
  warnings stay in their own module and do not grow. Keep modules warning-free anyway, and import
  the specific modules you need, because it keeps rebuilds small. The measurements are in
  `docs/reviews/lake-trace-bug.md`.

## Rules for prose

- Every file opens with a module docstring. It names the paper section and explains the idea in
  plain words.
- Every definition and theorem has a docstring that cites the paper's numbering, for example
  "Definition 2.4".
- Names say what a thing is (`interchangeIntervention`), not the paper's single letters.
- Write short sentences in the active voice. Define a term in bold where it first appears.

## Adding a paper

1. Put the formalization in `LeanInterp/<Name>/` with a root file `LeanInterp/<Name>.lean`.
2. Write `LeanInterp/<Name>/STATUS.md`. It maps each numbered item of the paper to its Lean name,
   file and status. It also lists the hypotheses we added and the errors we found.
3. Add a row to the table in `README.md` and an import line to `LeanInterp.lean`.
4. Look for shared concepts in `LeanInterp/Common/` and for bridges to the other papers.

## Checking a change

1. `lake build` exits with 0 and prints no warning from `LeanInterp/`.
2. A search for `sorry`, `admit` and `native_decide` finds nothing outside comments.
3. An independent reviewer reads the new statements against the paper.
4. `VERIFICATION_LOG.md` gets a dated entry: what was checked, how, and the result. Anything not
   checked is marked `UNVERIFIED`.

## External code

Libraries on other Lean versions are pinned as submodules in `external/` and are not built. We
port only what we need. Each ported declaration names its origin and license in its docstring,
and `NOTICE` lists each source. See [`external/README.md`](external/README.md).
