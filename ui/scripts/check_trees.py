#!/usr/bin/env python3
"""Check every curated tree in ui/trees: schema, writing rules, examples, and Lean names.

Usage: python3 ui/scripts/check_trees.py [tree-id ...]
Exit code 0 when every check passes. Lean names are checked against ui/data/decls.json
when ui/data/raw_decls.json exists (it is written by extract_decls.sh).
"""
import importlib.util
import json
import re
import sys
from pathlib import Path

UI = Path(__file__).resolve().parent.parent
TREES = UI / "trees"
CHECKS = UI / "checks"
DECLS = UI / "data" / "raw_decls.json"

ID_RE = re.compile(r"^[a-z0-9-]+$")
BANNED = ["—", "– ", " -- ", "delve", "crucial", "seamless", "leverage", "powerful",
          "elegant", "it's worth noting", "in essence"]


def load_checks(tree_id):
    path = CHECKS / f"{tree_id.replace('-', '_')}.py"
    if not path.exists():
        return None, path
    spec = importlib.util.spec_from_file_location(path.stem, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, path


def walk(node, depth=0):
    yield node, depth
    for c in node.get("children", []):
        yield from walk(c, depth + 1)


def check_tree(path, names):
    errs = []
    tree = json.loads(path.read_text())
    tid = tree.get("id", "")
    if tid != path.stem:
        errs.append(f"id {tid!r} differs from file name {path.stem!r}")
    for k in ["topic", "title", "paper", "root"]:
        if not tree.get(k):
            errs.append(f"missing {k}")
    if errs:
        return errs, 0, 0
    mod, cpath = load_checks(tid)
    seen = set()
    n_checked = n_unchecked = 0
    for node, depth in walk(tree["root"]):
        nid = node.get("id", "")
        where = f"{tid}/{nid}"
        if not ID_RE.match(nid):
            errs.append(f"{where}: bad id")
        if nid in seen:
            errs.append(f"{where}: duplicate id")
        seen.add(nid)
        for k in ["title", "idea", "notation", "lean"]:
            if not node.get(k):
                errs.append(f"{where}: missing {k}")
        kids = node.get("children", [])
        if kids and not 2 <= len(kids) <= 5:
            errs.append(f"{where}: {len(kids)} children (want 2 to 5)")
        text = " ".join(str(node.get(k, "")) for k in ["title", "idea", "example"])
        for b in BANNED:
            if b.lower() in text.lower():
                errs.append(f"{where}: banned phrase {b!r}")
        if text.count("$") % 2:
            errs.append(f"{where}: unbalanced $ in text")
        if names is not None:
            for n in node.get("lean", []):
                if n not in names:
                    errs.append(f"{where}: unknown Lean name {n}")
        if node.get("example"):
            if node.get("example_unchecked"):
                n_unchecked += 1
                continue
            fn = f"check_{nid.replace('-', '_')}"
            if mod is None or not hasattr(mod, fn):
                errs.append(f"{where}: example has no {fn}() in {cpath.name}")
                continue
            try:
                getattr(mod, fn)()
                n_checked += 1
            except Exception as e:  # noqa: BLE001
                errs.append(f"{where}: {fn}() failed: {type(e).__name__}: {e}")
    return errs, n_checked, n_unchecked


def main():
    names = None
    if DECLS.exists():
        names = {d["name"] for d in json.loads(DECLS.read_text())["decls"]}
    wanted = set(sys.argv[1:])
    total = []
    for path in sorted(TREES.glob("*.json")):
        if wanted and path.stem not in wanted:
            continue
        errs, ok, unk = check_tree(path, names)
        status = "OK" if not errs else f"{len(errs)} errors"
        print(f"{path.stem}: {status}; examples checked {ok}, marked unchecked {unk}")
        for e in errs:
            print("   ", e)
        total += errs
    if names is None:
        print("note: ui/data/raw_decls.json absent, Lean names not checked")
    sys.exit(1 if total else 0)


if __name__ == "__main__":
    main()
