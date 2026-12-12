// N122 (L191): the browser page in Chrome (Playwright), at 1440 and 390 px. The engine starts; the BaTiO₃-like example
// run as PSEUDO gives the command line's text, character for character; the Sr₂ScSbO₆ example run as a chain gives as
// many rows as the command's nodes; nothing scrolls sideways; no script error. Screenshots in web/validation/.
const { chromium } = require("playwright");
const { execFileSync } = require("child_process");
const fs = require("fs");
const os = require("os");
const path = require("path");
const site = process.env.SITE_URL || "http://127.0.0.1:8793";
const bin = process.env.ANTZA_BIN || path.join(os.homedir(), ".cargo/target/release/antza");
const root = path.resolve(__dirname, "../..");
const out = process.env.OUT_DIR || path.resolve(__dirname, "../validation");
fs.mkdirSync(out, { recursive: true });
const bcs = "99\n4.0 4.0 4.05 90 90 90\n4\nBa 1 1a 0 0 0\nTi 2 1b 0.5 0.5 0.45\nO 3 1b 0.5 0.5 0.02\nO 4 2c 0.5 0 0.53\n";
const tmp = path.join(os.tmpdir(), `antza-browser-${process.pid}.bcs`);
fs.writeFileSync(tmp, bcs);
const expected = execFileSync(bin, ["pseudo", tmp, "2", "--strain", "0.1"], { encoding: "utf8" });
fs.unlinkSync(tmp);
const course = path.join(root, "data/examples/course/sr2scsbo6/input_caseA_distorted_P21n.cif");
const nodes = JSON.parse(execFileSync(bin, ["chain", "0.02", "1.0", course, "4"], { encoding: "utf8" })).nodes.length;

(async () => {
  const browser = await chromium.launch({ headless: true, ...(process.env.BX ? { executablePath: process.env.BX } : {}) });
  const problems = [];
  for (const [w, h] of [[1440, 1000], [390, 900]]) {
    const page = await browser.newPage({ viewport: { width: w, height: h } });
    page.on("pageerror", (e) => problems.push(`${w}px: script error ${e.message}`));
    await page.goto(site + "/index.html");
    await page.waitForSelector("body[data-ready='yes']", { timeout: 120000 });
    await page.click("#ex-batio3");
    await page.waitForFunction(() => document.getElementById("filename").textContent === "batio3.bcs");
    await page.click("#run");
    await page.waitForSelector("body[data-result='pseudo']", { timeout: 300000 });
    const raw = await page.textContent("#raw");
    if (raw !== expected) problems.push(`${w}px: PSEUDO's text differs from the command line's`);
    const cases = await page.$$eval("table.cases tbody tr", (r) => r.length);
    const expectedCases = expected.split("\n").filter((l) => /^\d+\t/.test(l)).length;
    if (cases !== expectedCases) problems.push(`${w}px: ${cases} case rows, PSEUDO's text has ${expectedCases}`);
    await page.screenshot({ path: path.join(out, `pseudo-${w}.png`), fullPage: true });
    await page.click("#ex-sr2scsbo6");
    // the example is fetched: wait until it is in place (and the search switched to the chain) before running
    await page.waitForFunction(() => document.getElementById("filename").textContent === "input_caseA_distorted_P21n.cif" && document.getElementById("mode").value === "chain");
    await page.click("#run");
    await page.waitForSelector("body[data-result='chain']", { timeout: 300000 });
    const rows = await page.$$eval("table.nodes tbody tr", (r) => r.length);
    if (rows !== nodes) problems.push(`${w}px: ${rows} chain rows, the command has ${nodes} nodes`);
    const wide = await page.evaluate(() => [document.documentElement.scrollWidth > document.documentElement.clientWidth,
      [...document.querySelectorAll("*")].filter((e) => e.scrollWidth > e.clientWidth + 1 && getComputedStyle(e).overflowX !== "visible" && e.tagName !== "TEXTAREA").map((e) => e.tagName + "#" + e.id)]);
    if (wide[0]) problems.push(`${w}px: the page scrolls sideways`);
    if (wide[1].length) problems.push(`${w}px: inner sideways scroll in ${wide[1].join(", ")}`);
    await page.screenshot({ path: path.join(out, `chain-${w}.png`), fullPage: true });
    await page.close();
  }
  await browser.close();
  console.log(problems.length ? problems.join("\n") : `browser check: PSEUDO's text identical to the command line's, ${nodes} chain rows, nothing sideways, at 1440 and 390 px`);
  process.exit(problems.length ? 1 : 0);
})();
