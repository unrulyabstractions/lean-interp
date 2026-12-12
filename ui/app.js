/* LeanInterp explorer: idea -> components -> code.
 * Plain JavaScript, no build step. Data comes from data/index.js (curated trees, the name index)
 * and data/topics/<Topic>.js (every declaration of one topic), loaded as <script> files so the
 * page also works when opened from disk. */
"use strict";
const LI = (() => {
  const NODE_W = 236, NODE_H = 58, GAP_X = 64, GAP_Y = 12, CHUNK = 12, GROUP_AT = 8;
  const KIND = { t: "theorem", d: "def", s: "structure", c: "class", i: "inductive", a: "abbrev",
    f: "field", n: "instance", k: "constructor", x: "axiom", o: "opaque" };
  const DEFLIKE = new Set(["d", "s", "c", "i", "a", "f", "k", "n", "o", "x"]);
  const S = { index: null, topics: {}, waiting: {}, nameTopic: new Map(), kindOf: new Map(),
    treeOf: new Map(), trees: {}, root: null, focus: null, sel: null, tx: 40, ty: 40, k: 1,
    openTopics: new Set(), shown: {}, mode: "tree", map: null, mapNode: {}, mapSel: null, moved: false };
  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);

  /* ---------- data ---------- */
  function setIndex(ix) {
    S.index = ix;
    for (const [n, k, t] of ix.search) { S.nameTopic.set(n, ix.topics[t].id); S.kindOf.set(n, k); }
    for (const tr of ix.trees) {
      S.trees[tr.id] = tr;
      for (const n of tr.root.lean || []) if (!S.treeOf.has(n)) S.treeOf.set(n, tr.id);
    }
  }
  function addTopic(t, d) {
    S.topics[t] = d;
    (S.waiting[t] || []).forEach((f) => f());
    delete S.waiting[t];
  }
  function loadTopic(t) {
    if (!t || S.topics[t]) return Promise.resolve();
    return new Promise((res, rej) => {
      if (S.waiting[t]) { S.waiting[t].push(res); return; }
      S.waiting[t] = [res];
      const s = document.createElement("script");
      s.src = "data/topics/" + encodeURIComponent(t) + ".js";
      s.onerror = () => rej(new Error("cannot load topic " + t));
      document.head.appendChild(s);
    });
  }
  const loadFor = (names) => Promise.all([...new Set(names.map((n) => S.nameTopic.get(n)))].map(loadTopic));
  function decl(name) {
    return S.index.code[name] || (S.topics[S.nameTopic.get(name)] || {})[name] || null;
  }
  const kindOf = (name) => S.kindOf.get(name) || "?";
  const shortName = (n) => { const p = n.split("."); return p.length > 2 ? p.slice(-2).join(".") : n; };
  const ghUrl = (d) => `${S.index.repo}/blob/${S.index.commit}/${d.path}#L${d.l}-L${d.e}`;

  /* ---------- view nodes ---------- */
  let uid = 0;
  function V(type, props, parent) {
    return Object.assign({ uid: ++uid, type, parent: parent || null, kids: null, expanded: false }, props);
  }
  function declNode(name, parent) { return V("decl", { name }, parent); }
  function namesToNodes(names, parent) {
    const out = names.slice(0, CHUNK).map((n) => declNode(n, parent));
    if (names.length > CHUNK) out.push(V("more", { rest: names.slice(CHUNK) }, parent));
    return out;
  }
  function depGroups(names, parent) {
    if (names.length <= GROUP_AT) return names.map((n) => declNode(n, parent));
    const defs = names.filter((n) => DEFLIKE.has(kindOf(n)));
    const thms = names.filter((n) => !DEFLIKE.has(kindOf(n)));
    const out = [];
    if (defs.length) out.push(V("group", { label: "Definitions used", names: defs }, parent));
    if (thms.length) out.push(V("group", { label: "Lemmas used", names: thms }, parent));
    return out;
  }
  function childNames(v) {
    if (v.type === "cur") return v.node.children && v.node.children.length ? [] : v.node.lean || [];
    if (v.type === "decl") { const d = decl(v.name); return d ? d.p : []; }
    if (v.type === "group") return v.names;
    return [];
  }
  function childCount(v) {
    if (v.type === "cur") return v.node.children && v.node.children.length ? v.node.children.length : (v.node.lean || []).length;
    if (v.type === "decl") { const d = decl(v.name); return d ? d.p.length : 0; }
    if (v.type === "group") return v.names.length;
    if (v.type === "more") return v.rest.length;
    return 0;
  }
  async function ensureKids(v) {
    if (v.kids) return;
    if (v.type === "cur" && v.node.children && v.node.children.length) {
      v.kids = v.node.children.map((c) => V("cur", { node: c, tree: v.tree }, v));
      await loadFor(v.kids.flatMap(childNames));
      return;
    }
    const names = childNames(v);
    await loadFor(names);
    if (v.type === "cur") v.kids = names.map((n) => declNode(n, v));
    else if (v.type === "decl") v.kids = depGroups(names, v);
    else if (v.type === "group") v.kids = namesToNodes(names, v);
    else v.kids = [];
    await loadFor(v.kids.flatMap(childNames));
  }
  async function expandMore(v) {
    const p = v.parent;
    await loadFor(v.rest.slice(0, CHUNK));
    const i = p.kids.indexOf(v);
    p.kids.splice(i, 1, ...namesToNodes(v.rest, p));
  }
  function title(v) {
    if (v.type === "cur") return v.node.title;
    if (v.type === "decl") return shortName(v.name);
    if (v.type === "group") return `${v.label} (${v.names.length})`;
    return `${v.rest.length} more`;
  }
  function subtitle(v) {
    if (v.type === "cur") return (v.node.lean || [])[0] || "";
    if (v.type === "decl") {
      const d = decl(v.name);
      return (KIND[kindOf(v.name)] || "") + (d ? " · " + d.m.replace(/^LeanInterp\./, "") : "");
    }
    if (v.type === "group") return "raw dependencies";
    return "click to show";
  }
  function cls(v) {
    if (v.type === "cur") return "curated";
    if (v.type === "decl") return (v.skeleton ? "skel " : "") + (kindOf(v.name) === "t" ? "thm" : "def");
    return v.type === "group" ? "group" : "more";
  }
  const pathTo = (v) => { const p = []; for (let x = v; x; x = x.parent) p.unshift(x); return p; };

  /* ---------- opening trees ---------- */
  async function openTree(id, nodeId, push = true) {
    const tr = S.trees[id];
    if (!tr) return;
    const root = V("cur", { node: tr.root, tree: tr });
    const stack = [root];
    let target = root;
    while (stack.length) {          // expand every curated level
      const v = stack.pop();
      if (v.node.children && v.node.children.length) {
        await ensureKids(v); v.expanded = true; stack.push(...v.kids);
      }
      if (v.node.id === nodeId) target = v;
    }
    setRoot(root, target, push);
  }
  async function openDecl(name, push = true) {
    if (S.treeOf.has(name)) return openTree(S.treeOf.get(name), null, push);
    await loadFor([name]);
    if (!decl(name)) return;
    const root = V("decl", { name, skeleton: true });
    await ensureKids(root); root.expanded = true;
    setRoot(root, root, push);
  }
  function setRoot(root, sel, push) {
    leaveMap();
    S.root = root; S.focus = root; S.sel = sel;
    render(); fit(); renderList();
    if (push) writeHash();
  }
  function writeHash() {
    const r = S.root;
    let h = "";
    if (S.mode === "map") h = "#map" + (S.mapSel ? "=" + encodeURIComponent(S.mapSel.id) : "");
    else if (r.type === "cur") h = "#t=" + encodeURIComponent(r.tree.id) + (S.sel && S.sel.type === "cur" && S.sel !== r ? "&n=" + S.sel.node.id : "");
    else if (r.type === "decl") h = "#d=" + encodeURIComponent(r.name);
    if (location.hash !== h) history.replaceState(null, "", h || location.pathname);
  }
  function readHash() {
    const q = new URLSearchParams(location.hash.slice(1));
    if (q.get("t") && S.trees[q.get("t")]) return openTree(q.get("t"), q.get("n"), false);
    if (q.get("d")) return openDecl(q.get("d"), false);
    if (q.has("map") && S.map) {
      const id = q.get("map");
      return showMap(!id ? null : id.includes("~") ? { type: "edge", id } : { type: "node", id }, false);
    }
    const first = S.index.trees[0];
    if (first) return openTree(first.id, null, false);
  }

  /* ---------- layout and drawing ---------- */
  function layout(root) {
    let y = 0; const out = [], edges = [];
    (function rec(v, d) {
      v.x = d * (NODE_W + GAP_X);
      const kids = v.expanded && v.kids ? v.kids : [];
      if (!kids.length) { v.y = y; y += NODE_H + GAP_Y; }
      else {
        kids.forEach((c) => { rec(c, d + 1); edges.push([v, c]); });
        v.y = (kids[0].y + kids[kids.length - 1].y) / 2;
      }
      out.push(v);
    })(root, 0);
    return { nodes: out, edges };
  }
  const domOf = new Map();
  function render() {
    const host = $("nodes"), svg = $("edges");
    if (!S.focus) { host.innerHTML = ""; svg.innerHTML = ""; return; }
    const { nodes, edges } = layout(S.focus);
    const onPath = new Set(S.sel ? pathTo(S.sel) : []);
    const live = new Set();
    for (const v of nodes) {
      live.add(v.uid);
      let el = domOf.get(v.uid);
      if (!el) {
        el = document.createElement("div");
        el.addEventListener("click", (e) => { e.stopPropagation(); if (e.target.classList.contains("tg")) toggle(v); else select(v); });
        el.addEventListener("dblclick", (e) => { e.stopPropagation(); focusOn(v); });
        domOf.set(v.uid, el); host.appendChild(el);
      }
      const n = childCount(v);
      el.className = "node " + cls(v) + (v === S.sel ? " sel" : "") + (onPath.has(v) && v !== S.sel ? " onpath" : "") + (v === S.focus ? " root" : "");
      el.style.left = v.x + "px"; el.style.top = v.y + "px";
      el.title = v.type === "decl" ? v.name : plain(title(v));
      el.innerHTML = `<div class="t">${v.type === "cur" ? inline(title(v)) : esc(title(v))}</div><div class="s">${esc(subtitle(v))}</div>` +
        (n ? `<div class="tg" title="${v.expanded ? "Collapse" : "Expand " + n}">${v.expanded ? "&minus;" : n}</div>` : "");
    }
    for (const [id, el] of domOf) if (!live.has(id)) { el.remove(); domOf.delete(id); }
    let maxX = 0, maxY = 0;
    for (const v of nodes) { maxX = Math.max(maxX, v.x + NODE_W); maxY = Math.max(maxY, v.y + NODE_H); }
    svg.setAttribute("width", maxX); svg.setAttribute("height", maxY);
    svg.innerHTML = edges.map(([a, b]) => {
      const x1 = a.x + NODE_W, y1 = a.y + NODE_H / 2, x2 = b.x, y2 = b.y + NODE_H / 2, mx = (x1 + x2) / 2;
      return `<path class="${onPath.has(b) ? "hot" : ""}" d="M${x1},${y1} C${mx},${y1} ${mx},${y2} ${x2},${y2}"/>`;
    }).join("");
    S.bounds = { w: maxX, h: maxY };
    renderCrumbs(); renderDetail();
  }
  function applyTransform() { $("canvas").style.transform = `translate(${S.tx}px,${S.ty}px) scale(${S.k})`; }
  function fit() {
    if (S.mode === "map") return fitMap();
    const vp = $("viewport").getBoundingClientRect(), b = S.bounds || { w: 1, h: 1 };
    // Keep text readable: below 0.65 the tree is clipped and the user pans instead.
    S.k = Math.max(0.65, Math.min(1.1, (vp.width - 60) / b.w, (vp.height - 70) / b.h));
    S.tx = Math.max(24, (vp.width - b.w * S.k) / 2);
    const rootY = S.focus ? S.focus.y * S.k : 0;
    S.ty = b.h * S.k <= vp.height - 70 ? (vp.height - 40 - b.h * S.k) / 2 : vp.height / 2 - 40 - rootY;
    applyTransform();
  }
  function keepInPlace(v, fn) {
    const bx = v.x, by = v.y;
    return Promise.resolve(fn()).then(() => {
      render();
      if (v.x !== undefined) { S.tx += (bx - v.x) * S.k; S.ty += (by - v.y) * S.k; applyTransform(); }
    });
  }
  async function toggle(v) {
    if (v.type === "more") { const p = v.parent; await keepInPlace(p, () => expandMore(v)); return; }
    await keepInPlace(v, async () => { if (!v.expanded) { await ensureKids(v); v.expanded = true; } else v.expanded = false; });
    select(v);
  }
  function select(v) {
    if (v.type === "more") { toggle(v); return; }
    S.sel = v; render(); writeHash();
  }
  async function focusOn(v) {
    if (v.type === "more") return;
    if (!v.expanded && childCount(v)) { await ensureKids(v); v.expanded = true; }
    S.focus = v; S.sel = v; render(); fit(); writeHash();
  }
  function renderCrumbs() {
    const c = $("crumbs");
    if (!S.sel) { c.innerHTML = ""; return; }
    const p = pathTo(S.sel), fi = p.indexOf(S.focus);
    c.innerHTML = "";
    p.forEach((v, i) => {
      if (i) c.insertAdjacentHTML("beforeend", '<span class="sep">›</span>');
      const a = document.createElement("a");
      a.innerHTML = v.type === "cur" ? inline(title(v)) : esc(title(v));
      a.className = (v === S.sel ? "cur" : "") + (fi >= 0 && i < fi ? " above" : "");
      a.title = i < fi ? "Zoom out to this level" : "Select";
      a.onclick = () => { if (fi < 0 || i <= fi) { S.focus = v; S.sel = v; render(); fit(); } else select(v); };
      c.appendChild(a);
    });
  }

  /* ---------- text rendering ---------- */
  function tex(s, display) {
    try { return katex.renderToString(s, { displayMode: display, throwOnError: false, strict: "ignore" }); }
    catch (e) { return `<span class="katex-error">${esc(s)}</span>`; }
  }
  const plain = (s) => String(s).replace(/\$([^$]+)\$/g, "$1").replace(/\\(le|ge)\b/g, (m, x) => (x === "le" ? "≤" : "≥"));
  function inline(s) {
    // Bold may wrap code or math, so we mark it first and turn the marks into tags last.
    let open = false;
    let t = String(s).replace(/\*\*/g, () => ((open = !open) ? "\u0001" : "\u0002"));
    if (open) t = t.replace(/\u0001([^\u0001]*)$/, "**$1");
    // A formula keeps the punctuation that follows it on the same line.
    return t.split(/(\$[^$]+\$[.,;:)]?|`[^`]+`)/g).map((part) => {
      const m = part.match(/^\$([^$]+)\$([.,;:)]?)$/);
      if (m) return `<span class="nowrap">${tex(m[1].replace(/[\u0001\u0002]/g, ""), false)}${m[2]}</span>`;
      if (/^`[^`]+`$/.test(part)) return `<code>${esc(part.slice(1, -1))}</code>`;
      return esc(part);
    }).join("").replace(/\u0001/g, "<b>").replace(/\u0002/g, "</b>");
  }
  function md(s) {
    if (!s) return "";
    return s.split(/\n\s*\n/).map((para) => {
      const lines = para.split("\n");
      const h = para.match(/^#+\s+(.*)/);
      if (h && lines.length === 1) return `<p><b>${inline(h[1])}</b></p>`;
      // Plain lines make a paragraph; lines starting with "* " or "- " make a list.
      let out = "", text = [], items = null;
      const flushText = () => { if (text.length) out += `<p>${inline(text.join(" "))}</p>`; text = []; };
      const flushList = () => { if (items) out += "<ul>" + items.map((i) => `<li>${inline(i)}</li>`).join("") + "</ul>"; items = null; };
      for (const l of lines) {
        if (/^\s*[*-] /.test(l)) { flushText(); (items = items || []).push(l.replace(/^\s*[*-] /, "")); }
        else if (items && /^\s{2,}\S/.test(l)) items[items.length - 1] += " " + l.trim();
        else { flushList(); text.push(l); }
      }
      flushText(); flushList();
      return out;
    }).join("");
  }
  const KW = /\b(theorem|lemma|def|abbrev|structure|class|inductive|instance|where|fun|by|let|have|show|from|if|then|else|match|with|noncomputable|private|protected|variable|open|namespace|end|extends|deriving|Type|Prop|Sort)\b/g;
  function hl(code) {
    return code.split("\n").map((line) => {
      const i = line.indexOf("--");
      const head = i >= 0 ? line.slice(0, i) : line, tail = i >= 0 ? line.slice(i) : "";
      return esc(head).replace(KW, '<span class="kw">$1</span>') + (tail ? `<span class="cm">${esc(tail)}</span>` : "");
    }).join("\n");
  }
  function codeCard(name, withDoc = true) {
    const d = decl(name);
    if (!d) return `<div class="card"><div class="nm">${esc(name)}</div><div class="meta">not found in the extracted data</div></div>`;
    const file = d.path.split("/").slice(1).join("/");
    return `<div class="card"><div class="nm"><span class="k ${d.k}">${d.k.toUpperCase()}</span> ${esc(name)}</div>
      <div class="links"><a href="${esc(ghUrl(d))}" target="_blank" rel="noopener">${esc(file)}:${d.l}${d.e > d.l ? "–" + d.e : ""} on GitHub</a>
      <a data-open="${esc(name)}">Open as tree</a><span class="meta">used by ${d.un}</span></div>
      ${withDoc ? `<div class="doc">${md(d.d) || '<span class="meta">No docstring.</span>'}</div>` : ""}
      <pre class="sig">${hl(d.s)}</pre></div>`;
  }
  function depList(names, label) {
    if (!names.length) return "";
    return `<h2>${label} (${names.length})</h2><div class="deplist">` +
      names.map((n) => `<a data-open="${esc(n)}" title="${esc(n)}"><span class="k ${kindOf(n)}">${kindOf(n).toUpperCase()}</span> ${esc(shortName(n))}</a>`).join("") + "</div>";
  }
  function renderDetail() {
    const v = S.sel, el = $("detail");
    if (!v) { el.innerHTML = ""; return; }
    let h = "";
    if (v.type === "cur") {
      const n = v.node, tr = v.tree, depth = pathTo(v).length - 1;
      const checkFile = "ui/checks/" + tr.id.replace(/-/g, "_") + ".py";
      h += `<h1>${inline(n.title)}</h1><div class="meta">${esc(tr.topic)} · level ${depth} · ${esc(tr.paper)}</div>`;
      h += `<h2>Idea</h2><div class="idea">${inline(n.idea)}</div>`;
      if (n.notation) h += `<h2>Notation</h2><div class="notation">${tex(n.notation, true)}</div>`;
      if (n.example) {
        const badge = n.example_unchecked
          ? `<span class="badge warn" title="${esc(n.example_unchecked)}">not checked: ${esc(n.example_unchecked)}</span>`
          : `<span class="badge ok" title="Every number is recomputed by ${checkFile}">numbers checked by script</span>`;
        h += `<h2>Example</h2><div class="example">${inline(n.example)}</div><div style="margin-top:6px">${badge}</div>`;
      }
      if ((n.lean || []).length) h += `<h2>Code</h2>` + n.lean.map(codeCard).join("");
      if (!(n.children || []).length && (n.lean || []).length) h += `<div class="meta">Expand this node in the tree to walk down the raw dependency graph.</div>`;
    } else if (v.type === "decl") {
      const d = decl(v.name);
      h += `<h1 class="mono" style="font-size:15px;word-break:break-all">${esc(v.name)}</h1><div class="meta">${KIND[kindOf(v.name)] || ""} · ${d ? esc(d.m) : ""}</div>`;
      h += v.skeleton
        ? `<div class="banner">Not yet curated. This view is generated from the docstring and the dependency graph. Only the flagship theorems have written Idea, Notation and Example layers.</div>`
        : `<span class="badge">raw Lean declaration</span>`;
      if (d) {
        h += `<h2>Idea (from the docstring)</h2><div class="idea">${md(d.d) || '<span class="meta">No docstring.</span>'}</div>`;
        h += `<h2>Code</h2>` + codeCard(v.name, false);
        h += depList(d.p, "Uses");
        h += depList(d.u, d.un > d.u.length ? `Used by, first ${d.u.length} of ${d.un}` : "Used by");
      }
    } else if (v.type === "group") {
      h += `<h1>${esc(v.label)}</h1><div class="meta">${v.names.length} declarations used by ${esc(title(v.parent))}</div>` + depList(v.names, "Members");
    }
    el.innerHTML = h;
    el.scrollTop = 0;
    // Shrink a wide formula to fit its box; if it is still too wide, the box scrolls and says so.
    for (const box of el.querySelectorAll(".notation")) {
      const k = box.querySelector(".katex");
      if (!k || box.scrollWidth <= box.clientWidth) continue;
      const f = Math.max(0.62, (box.clientWidth - 26) / box.scrollWidth);
      k.style.fontSize = (1.05 * f).toFixed(3) + "em";
      if (box.scrollWidth > box.clientWidth + 1) box.classList.add("scrolls");
    }
  }


  /* ---------- connection map ---------- */
  /* Nodes are the folders of the library, edges the bridge files that relate two folders.
   * The data and the layout come from data/map.js, written by scripts/build_map.py. */
  function setMap(m) {
    S.map = m;
    for (const n of m.nodes) S.mapNode[n.id] = n;
    let w = 0, h = 0;
    for (const n of m.nodes) { w = Math.max(w, n.x + 3.8 * n.id.length + 10); h = Math.max(h, n.y + 30); }
    S.mapBounds = { w: w + 10, h: h + 10 };
  }
  const edgeKey = (e) => e.a + "~" + e.b;
  const edgeOf = (id) => S.map.edges.find((e) => edgeKey(e) === id);
  const nodeR = (n) => 6 + Math.min(16, 2.4 * Math.sqrt(n.nt / 30));
  const fileUrl = (path) => `${S.index.repo}/blob/${S.index.commit}/${path}`;
  function showMap(sel, push = true) {
    if (!S.map) return;
    if (sel && sel.type === "node" && !S.mapNode[sel.id]) sel = null;
    if (sel && sel.type === "edge" && !edgeOf(sel.id)) sel = null;
    const entering = S.mode !== "map";
    S.mode = "map"; S.mapSel = sel;
    document.body.classList.add("map-mode");
    renderMap(); renderMapDetail(); renderMapCrumbs();
    if (entering) fitMap();
    if (push) writeHash();
  }
  function leaveMap() {
    if (S.mode !== "map") return;
    S.mode = "tree";
    document.body.classList.remove("map-mode");
    renderList();
  }
  function readHashTree() {
    // Back from the map to the tree that was open before, or to the first tree.
    if (S.root) { const r = S.root; leaveMap(); setRoot(r, S.sel && pathTo(S.sel)[0] === r ? S.sel : r, true); }
    else { leaveMap(); openTree(S.index.trees[0].id); }
  }
  function fitMap() {
    const vp = $("viewport").getBoundingClientRect(), b = S.mapBounds;
    S.k = Math.max(0.45, Math.min(1.15, (vp.width - 30) / b.w, (vp.height - 60) / b.h));
    S.tx = (vp.width - b.w * S.k) / 2;
    S.ty = Math.max(8, (vp.height - 40 - b.h * S.k) / 2);
    applyTransform();
  }
  function renderMap() {
    const m = S.map, sel = S.mapSel, hotN = new Set(), hotE = new Set();
    if (sel && sel.type === "node") {
      hotN.add(sel.id);
      for (const e of m.edges) if (e.a === sel.id || e.b === sel.id) { hotE.add(edgeKey(e)); hotN.add(e.a); hotN.add(e.b); }
    } else if (sel) { hotE.add(sel.id); sel.id.split("~").forEach((x) => hotN.add(x)); }
    const svg = $("mapsvg");
    svg.setAttribute("width", S.mapBounds.w); svg.setAttribute("height", S.mapBounds.h);
    const E = m.edges.map((e) => {
      const A = S.mapNode[e.a], B = S.mapNode[e.b], k = edgeKey(e), nf = e.files.length;
      const w = nf ? Math.min(7, 1.3 + 1.2 * Math.log2(1 + nf)) : 1.3;
      const c = "me " + (nf ? "bridge" : e.kind === "analogy" ? "analogy" : "doc") + (hotE.has(k) ? " hot" : sel ? " dim" : "") + (sel && sel.id === k ? " sel" : "");
      const tip = `${e.a} and ${e.b}: ` + (nf ? `${nf} bridge file${nf > 1 ? "s" : ""}` : "documented link, no bridge file");
      const xy = `x1="${A.x}" y1="${A.y}" x2="${B.x}" y2="${B.y}"`;
      return `<g class="${c}" data-edge="${esc(k)}"><title>${esc(tip)}</title><line class="hit" ${xy}/><line class="vis" ${xy} style="stroke-width:${w.toFixed(2)}px"/></g>`;
    });
    const N = m.nodes.map((n) => {
      const r = nodeR(n);
      const c = "mn" + (n.trees.length ? " cur" : "") + (n.id === "Common" ? " common" : "") + (hotN.has(n.id) ? " hot" : sel ? " dim" : "") + (sel && sel.type === "node" && sel.id === n.id ? " sel" : "");
      const tip = `${n.id}${n.title ? ": " + n.title : ""} (${n.nt} theorems)`;
      return `<g class="${c}" data-node="${esc(n.id)}" transform="translate(${n.x},${n.y})"><title>${esc(tip)}</title><circle r="${r.toFixed(1)}"/><text y="${(r + 14).toFixed(1)}">${esc(n.id)}</text></g>`;
    });
    // Selected edges and nodes are drawn last so they sit on top.
    const hot = (s) => / hot/.test(s);
    svg.innerHTML = E.filter((s) => !hot(s)).join("") + E.filter(hot).join("") + N.filter((s) => !hot(s)).join("") + N.filter(hot).join("");
  }
  function renderMapCrumbs() {
    const c = $("crumbs");
    c.innerHTML = "";
    const a = document.createElement("a");
    a.textContent = "Connection map"; a.className = S.mapSel ? "" : "cur";
    a.onclick = () => showMap(null);
    c.appendChild(a);
    if (S.mapSel) {
      c.insertAdjacentHTML("beforeend", '<span class="sep">›</span>');
      const b = document.createElement("a");
      b.className = "cur"; b.textContent = S.mapSel.id.replace("~", " and ");
      c.appendChild(b);
    }
  }
  function nameChip(short, full) {
    if (!full) return `<code title="not resolved to a declaration">${esc(short)}</code>`;
    return `<a class="chip" data-open="${esc(full)}" title="${esc(full)}">${esc(short)}</a>`;
  }
  function declLinks(names) {
    return `<div class="deplist one">` + names.map((n) => `<a data-open="${esc(n)}" title="${esc(n)}"><span class="k ${kindOf(n)}">${kindOf(n).toUpperCase()}</span> ${esc(shortName(n))}</a>`).join("") + "</div>";
  }
  function fileCard(fid) {
    const f = S.map.files[fid];
    let h = `<div class="card"><div class="nm">${esc(fid)}.lean</div><div class="links"><a href="${esc(fileUrl(f.path))}" target="_blank" rel="noopener">${esc(f.path)} on GitHub</a>` +
      `<span class="meta">${f.nthm} theorems; connects ${f.folders.map(esc).join(", ")}</span></div>`;
    if (f.rows.length) {
      h += `<ul class="rows">` + f.rows.map((r) => `<li><div>${inline(r.s)}</div><div class="rn">${r.n.map(([s, full]) => nameChip(s, full)).join(" ")}${r.st ? ` <span class="st">${inline(r.st)}</span>` : ""}</div></li>`).join("") + "</ul>";
    } else if (f.thms.length) {
      h += `<div class="meta">No row in Bridges/STATUS.md. Theorems of the file${f.nthm > f.thms.length ? `, first ${f.thms.length} of ${f.nthm}` : ""}:</div>` + declLinks(f.thms);
    }
    return h + "</div>";
  }
  function renderMapDetail() {
    const el = $("detail"), m = S.map, sel = S.mapSel;
    let h = "";
    const deg = (id) => m.edges.filter((e) => e.files.length && (e.a === id || e.b === id)).length;
    if (!sel) {
      const nf = Object.keys(m.files).length, nb = m.edges.filter((e) => e.files.length).length;
      h += `<h1>Connection map</h1><div class="meta">${m.nodes.length} formalizations, ${nb} bridged pairs, ${nf} bridge files</div>`;
      h += `<div class="idea">Each node is a formalization, one folder of the library. Each edge is a bridge: Lean files that relate the definitions of two folders.</div>`;
      h += `<p>We read the folders of a bridge file from its name, from the constants its declarations use and from <code>docs/CONNECTIONS.md</code>. A file with more than two folders is drawn from its main folder to each other one. A dashed edge is a link drawn there with no bridge file behind it. Click a node for its trees and main declarations. Click an edge for the main theorems of its bridge files.</p>`;
      const top = m.nodes.slice().sort((a, b) => deg(b.id) - deg(a.id) || a.id.localeCompare(b.id));
      h += `<h2>Formalizations by number of bridges</h2><div class="deplist">` + top.map((n) => `<a data-map-node="${esc(n.id)}">${esc(n.id)} <span class="meta">${deg(n.id)}</span></a>`).join("") + "</div>";
    } else if (sel.type === "node") {
      const n = S.mapNode[sel.id];
      h += `<h1>${esc(n.id)}</h1><div class="meta">${n.title ? esc(n.title) + " · " : ""}${n.n} declarations, ${n.nt} theorems</div>`;
      if (n.status) h += `<div class="links"><a href="${esc(fileUrl(n.status))}" target="_blank" rel="noopener">${esc(n.status)} on GitHub</a></div>`;
      if (n.trees.length) h += `<h2>Curated trees (${n.trees.length})</h2>` + n.trees.map((t) => S.trees[t] ? `<div class="item" data-tree="${esc(t)}"><span class="star">★</span><span class="nm">${inline(S.trees[t].title)}</span></div>` : "").join("");
      const nb = m.edges.filter((e) => e.a === n.id || e.b === n.id).sort((a, b) => b.files.length - a.files.length);
      if (nb.length) h += `<h2>Bridges (${nb.length})</h2><div class="deplist">` + nb.map((e) => `<a data-map-edge="${esc(edgeKey(e))}">${esc(e.a === n.id ? e.b : e.a)} <span class="meta">${e.files.length ? e.files.length + (e.files.length > 1 ? " files" : " file") : "documented"}</span></a>`).join("") + "</div>";
      if ((n.solo || []).length) h += `<h2>Bridge files inside this folder (${n.solo.length})</h2><div class="deplist">` + n.solo.map((f) => `<a href="${esc(fileUrl(m.files[f].path))}" target="_blank" rel="noopener">${esc(f)}</a>`).join("") + "</div>";
      if (n.top.length) h += `<h2>Main declarations, from STATUS.md (${n.top.length}${n.ntop > n.top.length ? " of " + n.ntop : ""})</h2>` + declLinks(n.top);
    } else {
      const e = edgeOf(sel.id);
      h += `<h1>${esc(e.a)} and ${esc(e.b)}</h1><div class="meta">${e.files.length ? e.files.length + " bridge file" + (e.files.length > 1 ? "s" : "") : "documented link, no bridge file"} · <a data-map-node="${esc(e.a)}">${esc(e.a)}</a> · <a data-map-node="${esc(e.b)}">${esc(e.b)}</a></div>`;
      if (e.doc.length) h += `<div class="meta">In docs/CONNECTIONS.md: ${e.doc.map(esc).join("; ")}</div>`;
      h += e.files.map(fileCard).join("");
    }
    el.innerHTML = h;
    el.scrollTop = 0;
  }

  /* ---------- left list ---------- */
  function item(html, cls2, onclick, active) {
    const d = document.createElement("div");
    d.className = "item " + (cls2 || "") + (active ? " active" : "");
    d.innerHTML = html; d.onclick = onclick; return d;
  }
  function declItem(n, k, topic) {
    const cur = S.treeOf.has(n);
    return item(`${cur ? '<span class="star">★</span>' : `<span class="k ${k}">${k.toUpperCase()}</span>`}<span class="nm" title="${esc(n)}">${esc(shortName(n))}</span>` +
      (topic ? `<span class="tag">${esc(topic)}</span>` : ""), "", () => openDecl(n),
      S.root && S.root.type === "decl" && S.root.name === n);
  }
  function renderList() {
    const list = $("list"), q = $("search").value.trim().toLowerCase();
    list.innerHTML = "";
    if (q) {
      const words = q.split(/\s+/);
      const hits = S.index.search.filter(([n]) => { const l = n.toLowerCase(); return words.every((w) => l.includes(w)); });
      const rank = (k) => (k === "t" ? 0 : "dsciao".includes(k) ? 1 : 2);
      hits.sort((a, b) => rank(a[1]) - rank(b[1]) || a[0].length - b[0].length);
      const trees = S.index.trees.filter((t) => (t.title + " " + t.topic).toLowerCase().includes(q));
      if (trees.length) { list.insertAdjacentHTML("beforeend", '<div class="sec">Curated trees</div>'); trees.forEach((t) => list.appendChild(treeItem(t))); }
      list.insertAdjacentHTML("beforeend", `<div class="sec">${hits.length} declarations${hits.length > 300 ? ", first 300" : ""}</div>`);
      hits.slice(0, 300).forEach(([n, k, t]) => list.appendChild(declItem(n, k, S.index.topics[t].id)));
      return;
    }
    if (S.map) {
      list.insertAdjacentHTML("beforeend", '<div class="sec">Overview</div>');
      list.appendChild(item(`<span class="star">&#9672;</span><span class="nm">Connection map</span><span class="tag">${S.map.nodes.length} folders</span>`, "", () => showMap(null)));
    }
    list.insertAdjacentHTML("beforeend", '<div class="sec">Curated trees</div>');
    S.index.trees.forEach((t) => list.appendChild(treeItem(t)));
    list.insertAdjacentHTML("beforeend", '<div class="sec">All topics (uncurated skeletons)</div>');
    S.index.topics.forEach((t, ti) => {
      const open = S.openTopics.has(t.id);
      list.appendChild(item(`<span class="nm" title="${esc(t.title)}">${open ? "▾" : "▸"} ${esc(t.id)}</span><span class="tag">${t.nt} thm</span>`, "topic", () => {
        open ? S.openTopics.delete(t.id) : S.openTopics.add(t.id); renderList();
      }));
      if (open) {
        const box = document.createElement("div"); box.className = "sub-items";
        if (t.title) box.insertAdjacentHTML("beforeend", `<div class="meta" style="padding:2px 8px 4px;font-size:11.5px;color:var(--muted)">${esc(t.title)}</div>`);
        const thms = S.index.search.filter(([, k, tt]) => tt === ti && k === "t");
        const lim = S.shown[t.id] || 200;
        thms.slice(0, lim).forEach(([n, k]) => box.appendChild(declItem(n, k)));
        if (thms.length > lim) box.appendChild(item(`<span class="nm">show ${Math.min(500, thms.length - lim)} more of ${thms.length - lim}</span>`, "", () => { S.shown[t.id] = lim + 500; renderList(); }));
        list.appendChild(box);
      }
    });
  }
  function treeItem(t) {
    return item(`<span class="star">★</span><span class="nm" title="${esc(plain(t.title))}">${inline(t.title)}</span><span class="tag">${esc(t.topic)}</span>`, "",
      () => openTree(t.id), S.root && S.root.type === "cur" && S.root.tree.id === t.id);
  }

  /* ---------- wiring ---------- */
  function start() {
    if (!S.index) { document.body.innerHTML = "<p style='padding:20px'>data/index.js did not load. Run ui/scripts/build_site.py.</p>"; return; }
    const vp = $("viewport");
    let drag = null;
    vp.addEventListener("mousedown", (e) => { S.moved = false; drag = { x: e.clientX, y: e.clientY, tx: S.tx, ty: S.ty }; vp.classList.add("drag"); });
    window.addEventListener("mousemove", (e) => { if (!drag) return; if (Math.abs(e.clientX - drag.x) + Math.abs(e.clientY - drag.y) > 4) S.moved = true; S.tx = drag.tx + e.clientX - drag.x; S.ty = drag.ty + e.clientY - drag.y; applyTransform(); });
    window.addEventListener("mouseup", () => { drag = null; vp.classList.remove("drag"); });
    vp.addEventListener("wheel", (e) => {
      e.preventDefault();
      if (e.ctrlKey || e.metaKey) {
        const r = vp.getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
        const k2 = Math.min(2.5, Math.max(0.15, S.k * Math.exp(-e.deltaY * 0.01)));
        S.tx = mx - (mx - S.tx) * (k2 / S.k); S.ty = my - (my - S.ty) * (k2 / S.k); S.k = k2;
      } else { S.tx -= e.deltaX; S.ty -= e.deltaY; }
      applyTransform();
    }, { passive: false });
    const zoom = (f) => { const r = vp.getBoundingClientRect(), cx = r.width / 2, cy = r.height / 2, k2 = Math.min(2.5, Math.max(0.15, S.k * f));
      S.tx = cx - (cx - S.tx) * (k2 / S.k); S.ty = cy - (cy - S.ty) * (k2 / S.k); S.k = k2; applyTransform(); };
    $("zoom-in").onclick = () => zoom(1.25);
    $("zoom-out").onclick = () => zoom(0.8);
    $("fit").onclick = fit;
    $("map-btn").onclick = () => (S.mode === "map" ? readHashTree() : showMap(null));
    if (!S.map) $("map-btn").style.display = "none";
    $("mapsvg").addEventListener("click", (e) => {
      if (S.moved) return;
      const n = e.target.closest("[data-node]"), ed = e.target.closest("[data-edge]");
      if (n) showMap({ type: "node", id: n.dataset.node });
      else if (ed) showMap({ type: "edge", id: ed.dataset.edge });
    });
    $("expand-all").onclick = async () => {
      if (S.mode === "map") return;
      const stack = [S.focus];
      while (stack.length) { const v = stack.pop(); if (v.type === "cur" && v.node.children && v.node.children.length) { await ensureKids(v); v.expanded = true; stack.push(...v.kids); } }
      render(); fit();
    };
    $("theme").onclick = () => {
      const t = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
      document.documentElement.dataset.theme = t;
      try { localStorage.setItem("li-theme", t); } catch (e) { /* file:// without storage */ }
    };
    $("search").addEventListener("input", renderList);
    document.addEventListener("click", (e) => {
      const a = e.target.closest("[data-open]");
      if (a) { e.preventDefault(); openDecl(a.dataset.open); return; }
      const mn = e.target.closest("[data-map-node]"), me = e.target.closest("[data-map-edge]"), tr = e.target.closest("[data-tree]");
      if (mn) showMap({ type: "node", id: mn.dataset.mapNode });
      else if (me) showMap({ type: "edge", id: me.dataset.mapEdge });
      else if (tr) openTree(tr.dataset.tree);
    });
    window.addEventListener("resize", applyTransform);
    window.addEventListener("hashchange", readHash);
    renderList();
    readHash();
  }

  return { setIndex, addTopic, setMap, start, _state: S, openTree, openDecl, showMap };
})();
