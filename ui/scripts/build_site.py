#!/usr/bin/env python3
"""Build the data files of the static site from the extracted declarations and the curated trees.

Usage (from the repository root):
    python3 ui/scripts/build_site.py [--commit <sha>]

Inputs:  ui/data/raw_decls.json (written by ui/scripts/extract_decls.sh), ui/trees/*.json,
         the Lean sources under LeanInterp/, README.md (paper titles).
Outputs: ui/data/index.js and ui/data/topics/<Topic>.js, loaded by ui/index.html as plain
         <script> files so the page also works when opened from disk.

GitHub links point at the commit the declarations were extracted from (default: the newest
commit of origin/main whose LeanInterp/ tree equals the working tree's).
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
UI = ROOT / "ui"
DATA = UI / "data"
REPO = "https://github.com/unrulyabstractions/lean-interp"

KIND_CODE = {"theorem": "t", "def": "d", "structure": "s", "class": "c", "inductive": "i",
             "abbrev": "a", "field": "f", "instance": "n", "constructor": "k", "axiom": "x",
             "opaque": "o", "other": "?"}
SIG_MAX_LINES = 30


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True,
                          check=True).stdout.strip()


def source_commit():
    """The newest origin/main commit whose LeanInterp/ matches the working tree."""
    if subprocess.run(["git", "-C", str(ROOT), "diff", "--quiet", "origin/main", "--",
                       "LeanInterp", "LeanInterp.lean"]).returncode != 0:
        sys.exit("LeanInterp/ differs from origin/main: links would point at wrong lines. "
                 "Rebase first or pass --commit.")
    return git("rev-parse", "origin/main")


def topic_of(module):
    parts = module.split(".")
    return parts[1] if len(parts) > 1 else "LeanInterp"


def paper_titles():
    """Map a root module's topic to the paper row of README.md."""
    out = {}
    for line in (ROOT / "README.md").read_text().splitlines():
        m = re.match(r"^\|\s*(.+?)\s*\|\s*`([A-Za-z]+)`\s*\|\s*`LeanInterp/([A-Za-z]+)\.lean`", line)
        if m:
            title = re.sub(r"\*([^*]+)\*", r"\1", m.group(1))
            out[m.group(3)] = title
    return out


_src_cache = {}


def source_lines(module):
    if module not in _src_cache:
        p = ROOT / (module.replace(".", "/") + ".lean")
        _src_cache[module] = p.read_text().splitlines() if p.exists() else []
    return _src_cache[module]


def strip_doc(lines):
    """Drop a leading doc comment and attributes-only lines' doc from a declaration's lines."""
    text = "\n".join(lines)
    text = re.sub(r"^\s*/--.*?-/\s*\n?", "", text, count=1, flags=re.S)
    return text.splitlines()


def signature(kind, lines):
    """The statement of a theorem (proof elided), or the first lines of anything else."""
    body = strip_doc(lines)
    if kind == "theorem":
        out = []
        for ln in body:
            m = re.search(r":=\s*(by\b.*)?$|:=\s*$|\bwhere\s*$", ln)
            if m:
                out.append(ln[:m.start()].rstrip() + " := …")
                break
            out.append(ln)
            if ln.strip().startswith("|"):
                break
        body = out
    if len(body) > SIG_MAX_LINES:
        body = body[:SIG_MAX_LINES] + ["  …"]
    return "\n".join(body).rstrip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--commit")
    args = ap.parse_args()
    commit = args.commit or source_commit()

    raw = json.loads((DATA / "raw_decls.json").read_text())["decls"]
    decls = {}
    for d in raw:
        name = d["name"]
        if name in decls:  # a private name clashing with a public one
            name = name + " (private)"
        decls[name] = d
    used_by = {n: [] for n in decls}
    for n, d in decls.items():
        for dep in d["deps"]:
            if dep in used_by:
                used_by[dep].append(n)

    titles = paper_titles()
    topics = {}
    for n, d in decls.items():
        t = topic_of(d["module"])
        topics.setdefault(t, {})[n] = d

    def full(n):
        d = decls[n]
        lines = source_lines(d["module"])
        snippet = lines[d["line"] - 1:d["endLine"]]
        path = d["module"].replace(".", "/") + ".lean"
        return {
            "k": KIND_CODE.get(d["kind"], "?"),
            "m": d["module"],
            "l": d["line"],
            "e": d["endLine"],
            "d": d["doc"].strip(),
            "s": signature(d["kind"], snippet),
            "p": sorted(x for x in d["deps"] if x in decls and not x.startswith(n + ".")),
            "u": sorted(used_by[n])[:40],
            "un": len(used_by[n]),
            "pv": d["private"],
            "path": path,
        }

    (DATA / "topics").mkdir(parents=True, exist_ok=True)
    for old in (DATA / "topics").glob("*.js"):
        old.unlink()
    topic_list = []
    for t in sorted(topics):
        entries = {n: full(n) for n in sorted(topics[t])}
        (DATA / "topics" / f"{t}.js").write_text(
            "LI.addTopic(" + json.dumps(t) + "," + json.dumps(entries, ensure_ascii=False,
                                                               separators=(",", ":")) + ");\n")
        kinds = [d["kind"] for d in topics[t].values()]
        topic_list.append({"id": t, "title": titles.get(t, ""), "n": len(kinds),
                           "nt": kinds.count("theorem")})

    tree_files = sorted((UI / "trees").glob("*.json"))
    trees, code = [], {}
    errors = []

    def visit(node, tid):
        for n in node.get("lean", []):
            if n in decls:
                code[n] = full(n)
            else:
                errors.append(f"{tid}/{node.get('id')}: unknown Lean name {n}")
        for c in node.get("children", []):
            visit(c, tid)

    for p in tree_files:
        tr = json.loads(p.read_text())
        visit(tr["root"], tr["id"])
        trees.append(tr)
    trees.sort(key=lambda tr: (tr["topic"], tr["title"]))
    if errors:
        sys.exit("\n".join(errors))

    topic_idx = {t["id"]: i for i, t in enumerate(topic_list)}
    search = [[n, KIND_CODE[d["kind"]], topic_idx[topic_of(d["module"])]]
              for n, d in sorted(decls.items())]
    index = {"commit": commit, "repo": REPO, "topics": topic_list,
             "trees": trees, "code": code, "search": search}
    (DATA / "index.js").write_text(
        "LI.setIndex(" + json.dumps(index, ensure_ascii=False, separators=(",", ":")) + ");\n")
    print(f"commit {commit[:10]}: {len(decls)} declarations in {len(topic_list)} topics, "
          f"{len(trees)} curated trees, {len(search)} searchable names")


if __name__ == "__main__":
    main()
