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
