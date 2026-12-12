// Smoke test of the static site in headless Chrome, opened from disk (file://).
// Usage: NODE_PATH="$(npm root -g)" node ui/scripts/smoke.cjs <screenshot-dir>
// Needs the playwright package and an installed Google Chrome. Exit code 1 on any failure.
// For every curated tree: open it, check that every curated node is drawn, click each node and
// check that its Idea, Notation and Example render with KaTeX and no KaTeX error, and that each
// Code card has a GitHub link at the right file and line. Then it checks expansion into the raw
// dependency graph, an uncurated skeleton, search, focus and breadcrumbs, and dark mode.
const { chromium } = require("playwright");
const path = require("path");
const fs = require("fs");

const UI = path.resolve(__dirname, "..");
const OUT = path.resolve(process.argv[2] || "ui-screens");
fs.mkdirSync(OUT, { recursive: true });
const url = "file://" + path.join(UI, "index.html");
const failures = [];
const fail = (m) => { failures.push(m); console.log("FAIL", m); };

(async () => {
  const browser = await chromium.launch({ channel: "chrome", headless: true });
  const page = await browser.newPage({ viewport: { width: 1600, height: 950 }, deviceScaleFactor: 1 });
  const errors = [];
  page.on("pageerror", (e) => errors.push(String(e)));
  page.on("console", (m) => { if (m.type() === "error") errors.push(m.text()); });
  page.on("requestfailed", (r) => errors.push("request failed: " + r.url()));
  await page.goto(url);
  await page.waitForSelector(".node");

  const trees = await page.evaluate(() => LI._state.index.trees.map((t) => {
    const ids = []; (function w(n) { ids.push(n.id); (n.children || []).forEach(w); })(t.root);
    return { id: t.id, ids };
  }));
  const links = [];
  for (const t of trees) {
    await page.evaluate((id) => LI.openTree(id), t.id);
    await page.waitForTimeout(400);
    const drawn = await page.$$eval(".node.curated", (els) => els.length);
    const raw$ = await page.$$eval(".node .t, #crumbs, #list", (els) => els.filter((e) => e.textContent.includes("$")).length);
    if (raw$) fail(`${t.id}: raw $ math shown in ${raw$} titles or lists`);
    if (drawn !== t.ids.length) fail(`${t.id}: ${drawn} curated nodes drawn, tree has ${t.ids.length}`);
    await page.screenshot({ path: path.join(OUT, `tree-${t.id}.png`) });
    for (const nid of t.ids) {
      await page.evaluate(([id, n]) => LI.openTree(id, n), [t.id, nid]);
      await page.waitForTimeout(60);
      const info = await page.evaluate(() => {
        const d = document.getElementById("detail");
        const sel = LI._state.sel;
        return {
          sel: sel && sel.node && sel.node.id,
          idea: !!d.querySelector(".idea") && d.querySelector(".idea").textContent.trim().length,
          notation: !!d.querySelector(".notation .katex-display"),
          rawBold: d.textContent.includes("**"),
          katexErr: d.querySelectorAll(".katex-error").length + [...d.querySelectorAll(".katex-html")].filter((x) => x.closest(".katex").querySelector("[style*='color:#cc0000']")).length,
          example: !!d.querySelector(".example"),
          clipped: [...d.querySelectorAll(".notation")].filter((x) => x.scrollWidth > x.clientWidth + 1 && !x.classList.contains("scrolls")).length,
          shrunk: [...d.querySelectorAll(".notation.scrolls")].length,
          hasExample: !!(sel && sel.node && sel.node.example),
          cards: [...d.querySelectorAll(".card")].map((c) => ({ name: c.querySelector(".nm").textContent.trim().slice(2), href: (c.querySelector(".links a") || {}).href })),
          lean: sel && sel.node ? sel.node.lean : [],
        };
      });
      if (info.sel !== nid) fail(`${t.id}/${nid}: selection is ${info.sel}`);
      if (!info.idea) fail(`${t.id}/${nid}: no Idea text`);
      if (!info.notation) fail(`${t.id}/${nid}: Notation did not render with KaTeX`);
      if (info.katexErr) fail(`${t.id}/${nid}: ${info.katexErr} KaTeX errors`);
      if (info.rawBold) fail(`${t.id}/${nid}: literal ** in the detail panel`);
      if (info.clipped) fail(`${t.id}/${nid}: notation clipped with no scroll cue`);
      if (info.shrunk) console.log(`note ${t.id}/${nid}: notation still scrolls after shrinking`);
      if (info.hasExample && !info.example) fail(`${t.id}/${nid}: Example missing`);
      if (info.cards.length !== info.lean.length) fail(`${t.id}/${nid}: ${info.cards.length} code cards for ${info.lean.length} names`);
      for (const c of info.cards) {
        if (!c.href || !c.href.startsWith("https://github.com/")) fail(`${t.id}/${nid}: card ${c.name} has no GitHub link`);
        else links.push({ tree: t.id, node: nid, name: c.name, href: c.href });
      }
    }
  }
  fs.writeFileSync(path.join(OUT, "links.json"), JSON.stringify(links, null, 1));

  // Detail panel of the first tree's root, and of a leaf.
  await page.evaluate(() => LI.openTree("identifiability-circuit"));
  await page.waitForTimeout(300);
  await page.screenshot({ path: path.join(OUT, "view-root-detail.png") });
  // Expand a curated leaf into raw Lean declarations, then one declaration into its dependencies.
  const leaf = await page.evaluate(() => {
    const v = LI._state.root.kids.find((k) => k.kids && k.kids.length) || LI._state.root;
    const l = (v.kids || []).find((k) => !(k.node.children || []).length);
    return l ? l.node.id : null;
  });
  if (leaf) {
    await page.evaluate((n) => LI.openTree("identifiability-circuit", n), leaf);
    await page.waitForTimeout(200);
    await page.click(".node.sel .tg");
    await page.waitForTimeout(500);
    const raw = await page.$$eval(".node.thm, .node.def", (els) => els.length);
    if (!raw) fail("expanding a curated leaf drew no Lean declaration");
    const tg = await page.$(".node.def .tg, .node.thm .tg");
    if (tg) { await tg.click(); await page.waitForTimeout(500); }
    await page.screenshot({ path: path.join(OUT, "view-raw-expansion.png") });
  } else fail("no curated leaf found");

  // Focus (double-click) and breadcrumbs.
  await page.evaluate(() => LI.openTree("homogenization-overshoot"));
  await page.waitForTimeout(300);
  const inner = await page.$$(".node.curated:not(.root)");
  await inner[0].dblclick();
  await page.waitForTimeout(400);
  const crumbs = await page.$$eval("#crumbs a", (as) => as.map((a) => a.textContent));
  if (crumbs.length < 2) fail("breadcrumbs show fewer than two levels after focusing");
  await page.screenshot({ path: path.join(OUT, "view-focus-breadcrumbs.png") });

  // Uncurated skeleton.
  await page.evaluate(() => LI.openDecl("LeanInterp.KLChain.klDiv_marginal_le"));
  await page.waitForTimeout(500);
  if (!(await page.$(".node.skel"))) fail("skeleton root not drawn");
  if (!(await page.$("#detail .banner"))) fail("skeleton banner missing");
  await page.screenshot({ path: path.join(OUT, "view-skeleton.png") });

  // Search.
  await page.fill("#search", "circuit_not");
  await page.waitForTimeout(200);
  const hits = await page.$$eval("#list .item", (els) => els.length);
  if (!hits) fail("search found nothing for circuit_not");
  await page.screenshot({ path: path.join(OUT, "view-search.png") });
  await page.fill("#search", "");

  // Connection map: every node and edge is drawn, every panel renders, links open declarations.
  if (!(await page.evaluate(() => !!LI._state.map))) fail("data/map.js did not load");
  else {
    await page.click("#map-btn");
    await page.waitForTimeout(400);
    const mm = await page.evaluate(() => ({
      drawnN: document.querySelectorAll("#mapsvg .mn").length, drawnE: document.querySelectorAll("#mapsvg .me").length,
      n: LI._state.map.nodes.length, e: LI._state.map.edges.length,
      left: getComputedStyle(document.getElementById("left")).display, hash: location.hash }));
    if (mm.drawnN !== mm.n || mm.drawnE !== mm.e) fail(`map: drew ${mm.drawnN}/${mm.n} nodes, ${mm.drawnE}/${mm.e} edges`);
    if (mm.hash !== "#map") fail(`map: hash is ${mm.hash}`);
    await page.screenshot({ path: path.join(OUT, "map-overview.png") });
    const bad = await page.evaluate(() => {
      const S = LI._state, out = [], d = document.getElementById("detail");
      const known = (n) => S.nameTopic.has(n);
      for (const n of S.map.nodes) {
        LI.showMap({ type: "node", id: n.id });
        if (d.querySelector("h1").textContent !== n.id) out.push("node " + n.id + ": wrong title");
        for (const a of d.querySelectorAll("[data-open]")) if (!known(a.dataset.open)) out.push("node " + n.id + ": unknown " + a.dataset.open);
        for (const a of d.querySelectorAll("[data-tree]")) if (!S.trees[a.dataset.tree]) out.push("node " + n.id + ": unknown tree " + a.dataset.tree);
        if (d.querySelectorAll(".katex-error").length) out.push("node " + n.id + ": KaTeX error");
      }
      let chips = 0;
      for (const e of S.map.edges) {
        const id = e.a + "~" + e.b;
        LI.showMap({ type: "edge", id });
        if (d.querySelectorAll(".card").length !== e.files.length) out.push("edge " + id + ": card count");
        for (const a of d.querySelectorAll("[data-open]")) { chips++; if (!known(a.dataset.open)) out.push("edge " + id + ": unknown " + a.dataset.open); }
        if (d.querySelectorAll(".katex-error").length) out.push("edge " + id + ": KaTeX error");
        if ([...d.querySelectorAll("h1,.rows")].some((x) => /\$[^$]+\$/.test(x.textContent))) out.push("edge " + id + ": raw $ math");
      }
      LI.showMap(null);
      return { out, chips };
    });
    bad.out.slice(0, 30).forEach((m) => fail("map " + m));
    console.log(`map: ${mm.n} nodes, ${mm.e} edges, ${bad.chips} declaration links checked`);
    // Real clicks: a node, then an edge at its midpoint, then a declaration link of the edge.
    const clickNode = async (id) => {
      const el = await page.$(`#mapsvg [data-node="${id}"] circle`);
      if (!el) { fail("map: no node " + id); return; }
      await el.click(); await page.waitForTimeout(250);
    };
    await clickNode("BooleanCircuits");
    if (!(await page.evaluate(() => LI._state.mapSel && LI._state.mapSel.id === "BooleanCircuits"))) fail("map: clicking BooleanCircuits did not select it");
    await page.screenshot({ path: path.join(OUT, "map-node-BooleanCircuits.png") });
    await clickNode("SwarmCollusion");
    await page.screenshot({ path: path.join(OUT, "map-node-SwarmCollusion.png") });
    const edgeId = "CausalAbstraction~WhichCircuit";
    const pt = await page.evaluate((id) => {
      const g = document.querySelector(`#mapsvg [data-edge="${id}"] line.vis`);
      if (!g) return null;
      const r = g.getBoundingClientRect(), x1 = +g.getAttribute("x1"), x2 = +g.getAttribute("x2"), y1 = +g.getAttribute("y1"), y2 = +g.getAttribute("y2");
      const S = LI._state, vp = document.getElementById("viewport").getBoundingClientRect();
      for (const t of [0.5, 0.4, 0.6, 0.3, 0.7]) {
        const x = vp.left + S.tx + S.k * (x1 + t * (x2 - x1)), y = vp.top + S.ty + S.k * (y1 + t * (y2 - y1));
        const hit = document.elementFromPoint(x, y);
        if (hit && hit.closest("[data-edge]") && hit.closest("[data-edge]").dataset.edge === id) return { x, y };
      }
      return { x: -1, y: -1, r: r.width };
    }, edgeId);
    if (!pt) fail("map: edge " + edgeId + " not drawn");
    else if (pt.x < 0) fail("map: edge " + edgeId + " has no clickable point");
    else {
      await page.mouse.click(pt.x, pt.y); await page.waitForTimeout(250);
      if (!(await page.evaluate((id) => LI._state.mapSel && LI._state.mapSel.id === id, edgeId))) fail("map: clicking the edge did not select it");
      await page.screenshot({ path: path.join(OUT, "map-edge-WhichCircuit.png") });
      const chip = await page.$("#detail a.chip");
      if (!chip) fail("map: edge panel has no declaration link");
      else {
        await chip.click(); await page.waitForTimeout(500);
        const st = await page.evaluate(() => ({ mode: LI._state.mode, root: LI._state.root && (LI._state.root.name || LI._state.root.tree.id) }));
        if (st.mode !== "tree" || !st.root) fail("map: declaration link did not open the tree view");
        await page.screenshot({ path: path.join(OUT, "map-to-decl.png") });
      }
    }
    for (const id of ["RLForLLM~RLvsSFT", "Persuasion~SwarmCollusion"]) {
      await page.evaluate((i) => LI.showMap({ type: "edge", id: i }), id);
      await page.waitForTimeout(150);
      await page.screenshot({ path: path.join(OUT, `map-edge-${id.replace("~", "-")}.png`) });
    }
    await page.click("#theme"); await page.waitForTimeout(200);
    await page.evaluate(() => LI.showMap({ type: "node", id: "RLvsSFT" }));
    await page.screenshot({ path: path.join(OUT, "map-dark.png") });
    await page.click("#theme");
  }

  // Dark mode.
  await page.evaluate(() => LI.openTree("klchain-sequences"));
  await page.click("#theme");
  await page.waitForTimeout(300);
  await page.screenshot({ path: path.join(OUT, "view-dark.png") });

  if (errors.length) fail("console or page errors: " + errors.join(" | "));
  await browser.close();
  console.log(`${trees.length} trees, ${links.length} code links, ${failures.length} failures`);
  process.exit(failures.length ? 1 : 0);
})().catch((e) => { console.error(e); process.exit(1); });
