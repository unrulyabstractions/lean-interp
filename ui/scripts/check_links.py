#!/usr/bin/env python3
"""Check that every GitHub link of the site points at the right declaration.

For every declaration in ui/data/topics/*.js we read the file at the pinned commit with
`git show <commit>:<path>` and require the declaration's last name component inside the linked
line range. A generated declaration may instead sit on the line that generates it. Prints failures and exits 1 on any.
Usage: python3 ui/scripts/check_links.py
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "ui" / "data"
GEN = r"@\[|\binstance\b|\bderiving\b|\bstructure\b|\binductive\b|\bclass\b|\bextends\b|\battribute\s*\[|\bmacro\b"


def load(js, prefix):
    s = js.read_text()
    assert s.startswith(prefix) and s.rstrip().endswith(");"), js
    return s[len(prefix):s.rstrip().rfind(");")]


def main():
    index = json.loads(load(DATA / "index.js", "LI.setIndex("))
    commit = index["commit"]
    files, bad, n, generated = {}, [], 0, 0
    for js in sorted((DATA / "topics").glob("*.js")):
        body = load(js, "LI.addTopic(")
        topic, rest = body.split(",", 1)
        for name, d in json.loads(rest).items():
            if d["path"] not in files:
                files[d["path"]] = subprocess.run(
                    ["git", "-C", str(ROOT), "show", f"{commit}:{d['path']}"],
                    capture_output=True, text=True, check=True).stdout.splitlines()
            lines = files[d["path"]][d["l"] - 1:d["e"]]
            last = re.escape(name.split(".")[-1])
            text = "\n".join(lines)
            n += 1
            if re.search(rf"(?<![\w']){last}(?![\w'])", text):
                continue
            # Generated declarations (constructors, anonymous or derived instances, `ext`, `simps`
            # and `reassoc` lemmas, parent projections) are anchored at the line that generates them.
            if re.search(GEN, text):
                generated += 1
                continue
            bad.append(f"{name}: {d['path']}#L{d['l']}-L{d['e']}")
    print(f"commit {commit[:10]}: {n} declarations checked: {n - generated - len(bad)} name found "
          f"in the linked lines, {generated} generated and anchored at the generating line, "
          f"{len(bad)} bad links")
    for b in bad[:50]:
        print("  ", b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
