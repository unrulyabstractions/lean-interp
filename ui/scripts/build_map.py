#!/usr/bin/env python3
"""Build the data of the connection map: formalizations as nodes, bridges as edges.

Usage (from the repository root): python3 ui/scripts/build_map.py

Inputs:
  ui/data/raw_decls.json         every declaration with its module and the constants it uses
  LeanInterp/Bridges/**/*.lean   one bridge file each; its folders are read from its declarations
  LeanInterp/Bridges/STATUS.md   the main theorems of each bridge file (rows whose File cell names it)
  LeanInterp/<Folder>/STATUS.md  the main declarations of each formalization (its Lean name cells)
  docs/CONNECTIONS.md            the hand-drawn map; its edges are kept as documented links
  ui/trees/*.json                the curated trees of each folder
Output: ui/data/map.js, loaded by ui/index.html as a plain <script>.

A bridge file connects the folders it relates. We count the constants used by every declaration of
the file, by folder; a constant of another bridge file counts for that file's folders. A folder is
a side of the bridge when the file name names it (by its full name, or by an abbreviation in
NAME_HINTS when the file uses it), when it supplies at
least a quarter as many constants as the busiest folder, or when docs/CONNECTIONS.md draws the file
on an edge to it. Shared code in LeanInterp/Common is one node, used as a side only when the file
name names it or the file has no second side.
"""
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
UI = ROOT / "ui"
LEAN = ROOT / "LeanInterp"
BRIDGES = LEAN / "Bridges"
TOP_DECLS = 24
TOP_THMS = 12

HEAVY = 0.25  # a folder supplying a quarter of the constants of the busiest folder is a side
# Abbreviations in bridge file names.
NAME_HINTS = {"LLM": "Common", "Transformer": "Common", "LanguageModel": "Common",
              "Geiger": "CausalAbstraction", "Causal": "CausalAbstraction", "Zhu": "ConstructiveAbstraction",
              "LorenzTull": "CompositionalAbstraction", "Behavior": "BehaviorCategory",
              "Networks": "AbstractionNetworks", "Swarm": "SwarmCollusion", "Kalai": "Hallucination",
              "KM": "LearningInTheLimit", "SLT": "External", "RLTheory": "External", "TorchLean": "External",
              "Everitt": "RewardHacking", "Boolean": "BooleanCircuits", "Lyapunov": "CategoricalLyapunov"}
# Display names of the mermaid nodes of docs/CONNECTIONS.md that are not folder names.
MERMAID_ALIAS = {"Transformer": "Common", "External": "External"}


def folder_of(module):
    parts = module.split(".")
    return parts[1] if len(parts) > 1 and parts[0] == "LeanInterp" else None


def bridge_id(module):
    """`LeanInterp.Bridges.A.B` gives `A/B`, the path of the file under LeanInterp/Bridges."""
    return "/".join(module.split(".")[2:])


def split_row(line):
    cells = re.split(r"(?<!\\)\|", line.strip())
    return [c.strip().replace("\\|", "|") for c in cells[1:-1]]


def tables(path):
    """Yield (header, row) pairs of every markdown table of a file."""
    header = None
    for line in path.read_text().splitlines():
        if not line.startswith("|"):
            header = None
            continue
        cells = split_row(line)
        if header is None:
            header = [c.lower() for c in cells]
        elif all(re.fullmatch(r":?-+:?", c) for c in cells if c):
            continue
        else:
            yield header, cells


def col(header, *keys):
    for i, h in enumerate(header):
        if any(k in h for k in keys):
            return i
    return None


def ticks(s):
    return re.findall(r"`([^`]+)`", s)


class Resolver:
    """Resolve a short Lean name from a STATUS file to a declaration of a given set of modules."""

    def __init__(self, decls):
        self.by_last = {}
        for d in decls:
            if d["private"]:
                continue
            parts = d["name"].split(".")
            for k in range(1, min(4, len(parts)) + 1):
                self.by_last.setdefault(".".join(parts[-k:]), []).append(d)

    def __call__(self, tok, ok, rank=lambda d: 0):
        """The declaration named `tok` among those passing `ok`: lowest `rank` first, then
        theorems, then the shortest name."""
        tok = tok.strip()
        if not re.fullmatch(r"[\w.'₀-₉]+", tok):
            return None
        cands = [d for d in self.by_last.get(tok, []) if ok(d)]
        if not cands:
            return None
        cands.sort(key=lambda d: (rank(d), d["kind"] != "theorem", len(d["name"])))
        return cands[0]["name"]


def mermaid_edges(folders):
    text = (ROOT / "docs" / "CONNECTIONS.md").read_text()
    block = re.search(r"```mermaid\n(.*?)```", text, re.S)
    if not block:
        return []
    ids = {}
    for m in re.finditer(r'^\s*(\w+)\["([^"<]+)', block.group(1), re.M):
        word = m.group(2).split()[0]
        word = MERMAID_ALIAS.get(word, word)
        if word in folders:
            ids[m.group(1)] = word
    out = []
    for m in re.finditer(r"^\s*(\w+)\s+(---|-\.-)\s*(?:\|([^|]*)\|)?\s*(\w+)\s*$", block.group(1), re.M):
        a, kind, label, b = m.groups()
        if a in ids and b in ids and ids[a] != ids[b]:
            out.append((ids[a], ids[b], (label or "").strip(), "analogy" if kind == "-.-" else "bridge"))
    return out


def layout(nodes, edges, unit=135.0, iters=300):
    """Stress layout of the graph distances (SMACOF), then label overlaps pushed apart.

    Deterministic. The largest connected component gets the stress layout; the folders of the
    other components go in a row under it, side by side. Returns {id: (x, y)} in pixels.
    """
    comp = {n: n for n in nodes}  # connected components, by union and find

    def root(n):
        while comp[n] != n:
            n = comp[n]
        return n
    for e in edges:
        comp[root(e["a"])] = root(e["b"])
    groups = {}
    for n in sorted(nodes):
        groups.setdefault(root(n), []).append(n)
    big = max(groups.values(), key=len)
    ids = sorted(big)
    lone = [n for g in sorted(groups.values(), key=lambda g: (-len(g), g)) if g is not big for n in g]
    idx = {n: i for i, n in enumerate(ids)}
    N = len(ids)
    INF = 10 ** 9
    dist = [[0 if i == j else INF for j in range(N)] for i in range(N)]
    for e in edges:
        if e["a"] in idx and e["b"] in idx:
            i, j = idx[e["a"]], idx[e["b"]]
            dist[i][j] = dist[j][i] = 1
    for k in range(N):  # Floyd and Warshall
        for i in range(N):
            for j in range(N):
                if dist[i][k] + dist[k][j] < dist[i][j]:
                    dist[i][j] = dist[i][k] + dist[k][j]
    far = max(d for row in dist for d in row if d < INF) + 1
    D = [[(d if d < INF else far) * unit for d in row] for row in dist]
    pos = [[math.cos(2.4 * i) * unit * (1 + i % 5), math.sin(2.4 * i) * unit * (1 + i % 5)] for i in range(N)]
    for _ in range(iters):  # Guttman transform with weights 1/d^2
        new = []
        for i in range(N):
            sx = sy = sw = 0.0
            for j in range(N):
                if i == j:
                    continue
                w = 1.0 / (D[i][j] ** 2)
                dx, dy = pos[i][0] - pos[j][0], pos[i][1] - pos[j][1]
                d = math.hypot(dx, dy) or 1e-6
                sx += w * (pos[j][0] + D[i][j] * dx / d)
                sy += w * (pos[j][1] + D[i][j] * dy / d)
                sw += w
            new.append([sx / sw, sy / sw])
        pos = new
    # Put the widest spread horizontally.
    cx = sum(p[0] for p in pos) / N; cy = sum(p[1] for p in pos) / N
    sxx = sum((p[0] - cx) ** 2 for p in pos); syy = sum((p[1] - cy) ** 2 for p in pos)
    sxy = sum((p[0] - cx) * (p[1] - cy) for p in pos)
    th = 0.5 * math.atan2(2 * sxy, sxx - syy)
    c, s_ = math.cos(-th), math.sin(-th)
    pos = [[(p[0] - cx) * c - (p[1] - cy) * s_, (p[0] - cx) * s_ + (p[1] - cy) * c] for p in pos]
    # Push apart overlapping label boxes (circle above, label below).
    box = [(7.6 * len(n) + 14, 44) for n in ids]
    for _ in range(400):
        moved = False
        for i in range(N):
            for j in range(i + 1, N):
                ox = (box[i][0] + box[j][0]) / 2 - abs(pos[i][0] - pos[j][0])
                oy = (box[i][1] + box[j][1]) / 2 - abs(pos[i][1] - pos[j][1])
                if ox > 0 and oy > 0:
                    moved = True
                    if ox * 0.6 < oy:  # cheaper to separate sideways
                        sgn = 1 if pos[i][0] >= pos[j][0] else -1
                        pos[i][0] += sgn * ox / 2; pos[j][0] -= sgn * ox / 2
                    else:
                        sgn = 1 if pos[i][1] >= pos[j][1] else -1
                        pos[i][1] += sgn * oy / 2; pos[j][1] -= sgn * oy / 2
        if not moved:
            break
    M = 20
    minx = min(p[0] - box[i][0] / 2 for i, p in enumerate(pos)); miny = min(p[1] for p in pos)
    out = {n: (round(pos[i][0] - minx + M), round(pos[i][1] - miny + M + 20)) for i, n in enumerate(ids)}
    y = max(v[1] for v in out.values()) + 80
    x = M
    for n in lone:
        w = 7.6 * len(n) + 30
        out[n] = (round(x + w / 2), y)
        x += w
    return out


def main():
    raw = UI / "data" / "raw_decls.json"
    if not raw.exists():
        sys.exit("ui/data/raw_decls.json is missing: run ui/scripts/extract_decls.sh first")
    decls = json.loads(raw.read_text())["decls"]
    by_name = {d["name"]: d for d in decls}
    folders = sorted(p.stem for p in LEAN.glob("*.lean") if (LEAN / p.stem).is_dir() and p.stem != "Bridges")
    resolve = Resolver(decls)

    # Declarations per module and per folder.
    mod_decls, count, nthm = {}, {f: 0 for f in folders}, {f: 0 for f in folders}
    for d in decls:
        mod_decls.setdefault(d["module"], []).append(d)
        f = folder_of(d["module"])
        if f in count:
            count[f] += 1
            nthm[f] += d["kind"] == "theorem"

    # Folders of each bridge file. We count the constants each declaration of the file uses, by
    # folder; a constant of another bridge file counts once for each folder of that file.
    bmods = sorted(m for m in mod_decls if m.startswith("LeanInterp.Bridges."))
    direct, uses_bridge = {}, {}
    for m in bmods:
        fs, bs = Counter(), Counter()
        for d in mod_decls[m]:
            for dep in set(d["deps"]):
                dd = by_name.get(dep)
                if not dd or dd["module"] == m:
                    continue
                f = folder_of(dd["module"])
                if f == "Bridges":
                    bs[dd["module"]] += 1
                elif f in count:
                    fs[f] += 1
        direct[m], uses_bridge[m] = fs, bs
    documented = mermaid_edges(set(folders))
    doc_files = {}  # a file named on a CONNECTIONS.md edge connects that edge's two folders
    for a, b, label, _ in documented:
        for tok in re.split(r"[,\s]+", label):
            if re.fullmatch(r"[A-Z]\w*\*?", tok):
                for m in bmods:
                    fid = bridge_id(m)
                    if fid == tok or (tok.endswith("*") and fid.startswith(tok[:-1])):
                        doc_files.setdefault(m, set()).update((a, b))
    weights, chosen = {}, {}

    def name_pos(fid, f):
        """Where the file name names folder f, by full name or abbreviation (10**6 if it does not)."""
        keys = [f] + [k for k, v in NAME_HINTS.items() if v == f]
        hits = [fid.find(k) for k in keys if fid.find(k) >= 0]
        return min(hits) if hits else 10 ** 6

    def named(name):
        """Folders whose full name occurs in a file name, skipping one inside a longer match."""
        spans = [(mm.start(), mm.end(), f) for f in folders for mm in re.finditer(re.escape(f), name)]
        return [f for a, b, f in spans if not any(a2 <= a and b <= b2 and (a2, b2) != (a, b) for a2, b2, _ in spans)]

    def weight(m, seen=()):
        if m not in weights:
            w = Counter(direct.get(m, {}))
            for b, k in uses_bridge.get(m, {}).items():
                if b not in seen:
                    for f in choose(b, seen + (m,)):
                        w[f] += k
            weights[m] = w
        return weights[m]

    def choose(m, seen=()):
        """Folders named in the file name and used, folders it leans on, and documented ones."""
        if m in chosen:
            return chosen[m]
        w = weight(m, seen)
        name = bridge_id(m)
        hinted = set(named(name))
        hinted |= {f for k, f in NAME_HINTS.items() if k in name and w.get(f)}
        top = max((v for f, v in w.items() if f != "Common"), default=0)
        heavy = {f for f, v in w.items() if f != "Common" and v >= max(3, HEAVY * top)}
        fs = hinted | heavy | doc_files.get(m, set())
        if len(fs) < 2 and w.get("Common", 0) >= 3:
            fs.add("Common")
        chosen[m] = fs
        return fs

    # Main theorems of each bridge file, from Bridges/STATUS.md.
    rows = {}
    for st in sorted(BRIDGES.rglob("STATUS.md")):
        for header, cells in tables(st):
            fi, li, si = col(header, "file"), col(header, "lean"), col(header, "status")
            if fi is None or fi >= len(cells):
                continue
            for fname in ticks(cells[fi]):
                fid = fname.removesuffix(".lean").removeprefix("Bridges/")
                mod = "LeanInterp.Bridges." + fid.replace("/", ".")
                # The file's own declarations first, then other bridges, then the rest.
                rank = lambda d, mod=mod: (0 if d["module"] == mod else
                                           1 if d["module"].startswith("LeanInterp.Bridges.") else 2)
                names = []
                for tok in ticks(cells[li]) if li is not None and li < len(cells) else []:
                    full = resolve(tok, lambda d: True, rank)
                    names.append([tok, full])
                rows.setdefault(fid, []).append({
                    "s": cells[0], "st": cells[si] if si is not None and si < len(cells) else "",
                    "n": names})

    files, edges = {}, {}
    for m in bmods:
        fid = bridge_id(m)
        fs = sorted(choose(m))
        thms = sorted((d for d in mod_decls[m] if d["kind"] == "theorem" and not d["private"]),
                      key=lambda d: d["line"])
        files[fid] = {"path": "LeanInterp/" + m.split(".", 1)[1].replace(".", "/") + ".lean",
                      "folders": fs, "rows": rows.get(fid, []),
                      "thms": [d["name"] for d in thms][:TOP_THMS], "nthm": len(thms),
                      "n": len(mod_decls[m])}
        # A file with more than two sides is drawn as a star from its main folder: the first
        # folder its name names, or else the folder it uses most.
        if len(fs) > 2:
            first = [f for _, f in sorted((name_pos(fid, f), f) for f in fs) if name_pos(fid, f) < 10 ** 6]
            hub = first[0] if first else max(fs, key=lambda f: weights[m].get(f, 0))
            pairs = [tuple(sorted((hub, f))) for f in fs if f != hub]
        else:
            pairs = [tuple(fs)] if len(fs) == 2 else []
        for a, b in pairs:
            e = edges.setdefault((a, b), {"a": a, "b": b, "files": [], "doc": [], "kind": "bridge"})
            e["files"].append(fid)
    for a, b, label, kind in documented:
        key = tuple(sorted((a, b)))
        e = edges.get(key)
        if e is None:
            e = edges[key] = {"a": key[0], "b": key[1], "files": [], "doc": [], "kind": kind}
        if label and label not in e["doc"]:
            e["doc"].append(label)

    # Nodes: paper titles, curated trees, main declarations from each STATUS.md.
    titles = {}
    for line in (ROOT / "README.md").read_text().splitlines():
        mm = re.match(r"^\|\s*(.+?)\s*\|\s*`([A-Za-z]+)`\s*\|\s*`LeanInterp/([A-Za-z]+)\.lean`", line)
        if mm:
            titles[mm.group(3)] = re.sub(r"\*([^*]+)\*", r"\1", mm.group(1))
    trees = {}
    for p in sorted((UI / "trees").glob("*.json")):
        tr = json.loads(p.read_text())
        seen = set()
        stack = [tr["root"]]
        while stack:
            n = stack.pop()
            for nm in n.get("lean", []):
                d = by_name.get(nm)
                if d:
                    seen.add(folder_of(d["module"]))
            stack += n.get("children", [])
        for f in seen | {tr["topic"]}:
            if f in count:
                trees.setdefault(f, []).append(tr["id"])
    nodes = {}
    for f in folders:
        top = []
        st = LEAN / f / "STATUS.md"
        if st.exists():
            ok = lambda d, f=f: folder_of(d["module"]) == f
            for header, cells in tables(st):
                li, fi = col(header, "lean"), col(header, "file")
                if li is None or li >= len(cells):
                    continue
                files_here = {x.removesuffix(".lean").replace("/", ".")
                              for x in (ticks(cells[fi]) if fi is not None and fi < len(cells) else [])}
                rank = lambda d, fh=files_here, f=f: 0 if d["module"].removeprefix(f"LeanInterp.{f}.") in fh else 1
                for tok in ticks(cells[li]):
                    full = resolve(tok, ok, rank)
                    if full and full not in top:
                        top.append(full)
        nodes[f] = {"id": f, "title": titles.get(f, ""), "n": count[f], "nt": nthm[f],
                    "trees": sorted(set(trees.get(f, []))), "top": top[:TOP_DECLS], "ntop": len(top),
                    "status": f"LeanInterp/{f}/STATUS.md" if st.exists() else ""}
    for fid, v in files.items():
        if len(v["folders"]) == 1:
            nodes[v["folders"][0]].setdefault("solo", []).append(fid)
    elist = sorted(edges.values(), key=lambda e: (e["a"], e["b"]))
    pos = layout(nodes, elist)
    for f, (x, y) in pos.items():
        nodes[f]["x"], nodes[f]["y"] = x, y
    out = {"nodes": [nodes[f] for f in folders], "edges": elist, "files": files}
    (UI / "data" / "map.js").write_text(
        "LI.setMap(" + json.dumps(out, ensure_ascii=False, separators=(",", ":")) + ");\n")
    lone = [f for f in folders if not any(f in (e["a"], e["b"]) for e in elist)]
    single = [fid for fid, v in files.items() if len(v["folders"]) < 2]
    print(f"map: {len(folders)} folders, {len(elist)} edges from {len(files)} bridge files "
          f"and {len(documented)} documented links; {sum(len(v['rows']) for v in files.values())} status rows")
    print(f"  folders with no bridge: {', '.join(lone) or 'none'}")
    print(f"  bridge files inside one folder: {len(single)} ({', '.join(single[:12])}{' …' if len(single) > 12 else ''})")


if __name__ == "__main__":
    main()
