# Companion document

`build/main.pdf` explains every part of the Lean library in informal mathematics. Each chapter
follows one folder of `LeanInterp/`, states its definitions and results in ordinary notation, and
names the Lean declaration behind each statement.

Build it with `make` (needs a TeX distribution with `latexmk`). `make chapter CH=<name>` builds
one chapter from `chapters/<name>.tex`. Shared notation lives in `notation.tex`.
