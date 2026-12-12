# Explorer: ideas, components, code

A static page that explains the library from the idea down to the Lean code. Open
`ui/index.html` in a browser. It needs no server and no build, so it also works from a clone and
on GitHub Pages.

Each flagship theorem has a **decomposition tree**. Level 0 is the paper's claim. Each level
splits a node into two to five components, down to Lean declarations. Every node has four layers:

* **Idea**: what the node says, in one or two sentences.
* **Notation**: a short sketch of the statement in KaTeX.
* **Example**: a tiny case with small numbers. A script in `ui/checks/` recomputes every number.
* **Code**: the Lean declarations, their docstrings and statements, and a GitHub link to the
  exact lines.

A leaf expands into the raw dependency graph, one declaration at a time. Every other theorem of
the library opens as an uncurated skeleton, built from its docstring and its dependencies.

The **connection map** (the Map button) draws the library as a graph. A node is a formalization,
one folder of `LeanInterp/`. An edge is a bridge: the files of `LeanInterp/Bridges/` that relate
the definitions of two folders. A folder is a side of a bridge file when the file name names it,
when the file uses many of its constants, or when `docs/CONNECTIONS.md` draws the file on an edge
to it. A file with more than two sides is drawn from its main folder to each other one. Clicking a node lists its
curated trees and the main declarations of its `STATUS.md`. Clicking an edge lists the main
theorems of each bridge file, from `LeanInterp/Bridges/STATUS.md`.

## What we reused

We reuse Lean's own environment. A small metaprogram imports the built library and reads, for each
declaration, its docstring, source range and the constants its statement and proof use. The same
data feed doc-gen4 and leanblueprint, but doc-gen4 has no layer for curated explanations, and a
blueprint needs a LaTeX source with `\uses` written by hand for every node. The page itself uses
KaTeX (vendored in `vendor/katex`) and plain JavaScript.

## Layout

| Path | Contents |
|---|---|
| `index.html`, `app.js`, `style.css` | The page |
| `trees/*.json` | The curated trees; `trees/SCHEMA.md` gives the format |
| `checks/*.py` | One check per example; each recomputes the example's numbers |
| `scripts/ExtractDecls.lean` | The metaprogram that reads the declarations |
| `scripts/extract_decls.sh` | Runs it (under a shared build slot when one exists) |
| `scripts/build_site.py` | Writes `data/index.js` and `data/topics/*.js` |
| `scripts/build_map.py` | Writes `data/map.js`: the connection map, its layout and its panels |
| `scripts/check_trees.py` | Checks the trees: format, writing rules, examples, Lean names |
| `scripts/check_links.py` | Checks that every GitHub link lands on its declaration |
| `scripts/smoke.cjs` | Opens the page in headless Chrome, clicks every curated node, takes screenshots |

## Rebuilding the data

```
lake build
bash ui/scripts/extract_decls.sh        # writes ui/data/raw_decls.json (not committed)
python3 ui/scripts/check_trees.py
python3 ui/scripts/build_site.py        # links pin the origin/main commit with the same LeanInterp/
python3 ui/scripts/build_map.py
python3 ui/scripts/check_links.py
NODE_PATH="$(npm root -g)" node ui/scripts/smoke.cjs /tmp/ui-shots   # needs playwright and Chrome
```

## Hosting

A static host needs `index.html`, `app.js`, `style.css`, `data/index.js`, `data/map.js`,
`data/topics/*.js` and `vendor/katex/` (with its `fonts/`). Nothing else under `ui/` is served.

## Adding a curated tree

Write `trees/<id>.json` following `trees/SCHEMA.md`, and `checks/<id>.py` with one
`check_<node>()` per example. Run `check_trees.py` until it prints OK, then `build_site.py`.
