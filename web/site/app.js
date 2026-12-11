// The page of Antza in the browser (N122): the structure from a file, a paste or an example; one of three searches;
// the answer as the command gives it. Every computation is done by the worker on this computer.
const $ = (id) => document.getElementById(id);
const worker = new Worker("worker.js", { type: "module" });
let next = 1;
const waiting = new Map();

worker.onmessage = (e) => {
  const m = e.data;
  if ("ready" in m) {
    $("engine").textContent = m.ready ? m.version : "the engine could not start";
    $("status").textContent = m.ready ? "Ready." : `The engine could not start: ${m.error}`;
    $("run").disabled = !m.ready;
    document.body.dataset.ready = m.ready ? "yes" : "no";
    return;
  }
  const done = waiting.get(m.id);
  if (done) {
    waiting.delete(m.id);
    done(m);
  }
};

function call(args, files) {
  return new Promise((resolve) => {
    const id = next++;
    waiting.set(id, resolve);
    worker.postMessage({ id, args, files });
  });
}

const EXAMPLES = {
  batio3: { name: "batio3.bcs", text: "99\n4.0 4.0 4.05 90 90 90\n4\nBa 1 1a 0 0 0\nTi 2 1b 0.5 0.5 0.45\nO 3 1b 0.5 0.5 0.02\nO 4 2c 0.5 0 0.53\n" },
  sr2scsbo6: { name: "input_caseA_distorted_P21n.cif", url: "examples/input_caseA_distorted_P21n.cif" },
};

async function loadExample(key) {
  const ex = EXAMPLES[key];
  const text = ex.text ?? (await (await fetch(ex.url)).text());
  $("structure").value = text;
  $("filename").textContent = ex.name;
  $("mode").value = key === "batio3" ? "pseudo" : "chain";
  showOptions();
}

function showOptions() {
  const mode = $("mode").value;
  for (const el of document.querySelectorAll("[data-for]")) el.hidden = !el.dataset.for.split(" ").includes(mode);
}

function isBcs(text) {
  const first = text.split("\n").map((l) => l.trim()).find((l) => l);
  return /^\d{1,3}$/.test(first ?? "") && +first >= 1 && +first <= 230;
}

function esc(s) {
  return String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
}

function chainTable(card) {
  const rows = card.nodes.map((n) => `<tr><td data-label="Step">${n.depth}</td><td data-label="Group"><span class="sg">${esc(n.hm)}</span> <span class="num">(${n.number})</span></td><td data-label="Kind">${n.kind === "-" ? "start" : n.kind}${n.kind === "-" ? "" : " " + n.index}</td><td data-label="Largest u (Å)">${n.max_displacement.toFixed(4)}</td><td data-label="Mean u (Å)">${n.mean_displacement.toFixed(4)}</td><td data-label="Bound from the start (Å)">${n.bound_from_start.toFixed(4)}</td></tr>`).join("");
  return `<table class="nodes"><thead><tr><th>Step</th><th>Group</th><th>Kind, index</th><th>Largest u (Å)</th><th>Mean u (Å)</th><th>Bound from the start (Å)</th></tr></thead><tbody>${rows}</tbody></table>`;
}

// PSEUDO's text read back into its tables: the summary of cases, then each case's displacements (tab-separated rows)
function pseudoTables(text) {
  const lines = text.split("\n");
  const at = (re, from = 0) => lines.findIndex((l, i) => i >= from && re.test(l));
  const h = at(/^Case #\t/);
  const cases = [];
  for (let i = h + 1; h >= 0 && i < lines.length && /^\d+\t/.test(lines[i]); i++) cases.push(lines[i].split("\t"));
  if (!cases.length) return `<p class="found">No minimal supergroup within the tolerance.</p>`;
  const td = (label, v, cls = "") => `<td data-label="${label}"${cls ? ` class="${cls}"` : ""}>${esc(v)}</td>`;
  let html = `<table class="cases"><thead><tr><th>Case</th><th>Supergroup G</th><th>i</th><th>ik</th><th>(P, p)</th><th>Δmax (Å)</th><th>umax (Å)</th></tr></thead><tbody>`;
  html += cases.map((c) => `<tr>${td("Case", c[0])}${td("Supergroup G", c[1], "sg")}${td("Index i", c[2])}${td("Index ik", c[3])}${td("(P, p)", c[4], "tr")}${td("Δmax (Å)", c[5])}${td("umax (Å)", c[6])}</tr>`).join("");
  html += `</tbody></table>`;
  let from = at(/^Idealized structures/);
  for (const c of cases) {
    const head = at(new RegExp(`^${c[0]}# Supergroup`), from);
    const start = at(/^Atom\t/, head);
    if (head < 0 || start < 0) continue;
    const rows = [];
    for (let i = start + 1; i < lines.length && lines[i].includes("\t"); i++) rows.push(lines[i].split("\t"));
    html += `<h3>Case ${esc(c[0])}: <span class="sg">${esc(c[1])}</span>, <span class="tr">${esc(c[4])}</span></h3>`;
    html += `<table class="atoms"><thead><tr><th>Atom</th><th>Idealised coordinates</th><th>ux</th><th>uy</th><th>uz</th><th>|u| (Å)</th></tr></thead><tbody>`;
    html += rows.map((r) => `<tr>${td("Atom", r[0])}${td("Idealised coordinates", r[1], "xyz")}${td("ux", r[2])}${td("uy", r[3])}${td("uz", r[4])}${td("|u| (Å)", r[5])}</tr>`).join("");
    html += `</tbody></table>`;
    from = start;
  }
  return html + `<p class="note">ux, uy and uz in fractions of the cell, the original position minus the idealised one; |u| in Å, as PSEUDO gives them.</p>`;
}

async function runSearch() {
  const text = $("structure").value;
  if (!text.trim()) {
    $("status").textContent = "Give a structure first: a CIF, PSEUDO's text, or one of the examples.";
    return;
  }
  const mode = $("mode").value;
  const name = $("filename").textContent && $("filename").textContent !== "pasted" ? $("filename").textContent : isBcs(text) ? "structure.bcs" : "structure.cif";
  let args;
  if (mode === "pseudo") args = ["pseudo", name, $("tol").value || "2", "--strain", $("pstrain").value || "0.1"];
  else if (mode === "chain") args = ["chain", $("strain").value || "0.02", $("disp").value || "1.0", name, $("depth").value || "4"];
  else args = ["find", $("symprec").value || "0.001", name];
  if (mode !== "pseudo" && isBcs(text)) {
    $("status").textContent = "PSEUDO's text is read by the PSEUDO search; the other two read a CIF.";
    return;
  }
  $("run").disabled = true;
  $("status").textContent = "Computing on this computer…";
  $("output").innerHTML = "";
  const r = await call(args, { [name]: text });
  $("run").disabled = false;
  if (r.code !== 0) {
    $("status").textContent = "The engine refused this input.";
    $("output").innerHTML = `<pre class="err">${esc(r.stderr || "no message")}</pre>`;
    return;
  }
  $("status").textContent = `Done in ${(r.ms / 1000).toFixed(1)} s, on this computer.`;
  let html = "";
  if (mode === "pseudo") {
    html = pseudoTables(r.stdout);
  } else if (mode === "chain") {
    const card = JSON.parse(r.stdout);
    html = chainTable(card);
  } else if (mode === "find") {
    const card = JSON.parse(r.stdout);
    const f = Array.isArray(card.results) ? card.results[0] : card;
    html = f && f.hm ? `<p class="found">The structure's group: <span class="sg">${esc(f.hm)}</span> <span class="num">(${esc(f.number)})</span></p>` : "";
  }
  html += `<details><summary>${mode === "pseudo" ? "PSEUDO's layout, as text" : "The card, as the command prints it"}</summary><pre id="raw">${esc(r.stdout)}</pre></details>`;
  $("output").innerHTML = html;
  $("copy").hidden = false;
  $("copy").dataset.text = r.stdout;
  document.body.dataset.result = mode;
}

$("mode").addEventListener("change", showOptions);
$("run").addEventListener("click", runSearch);
$("ex-batio3").addEventListener("click", () => loadExample("batio3"));
$("ex-sr2scsbo6").addEventListener("click", () => loadExample("sr2scsbo6"));
$("structure").addEventListener("input", () => { $("filename").textContent = "pasted"; });
$("file").addEventListener("change", async (e) => {
  const f = e.target.files[0];
  if (!f) return;
  $("structure").value = await f.text();
  $("filename").textContent = f.name;
  if (isBcs($("structure").value)) { $("mode").value = "pseudo"; showOptions(); }
});
const drop = $("structure");
drop.addEventListener("dragover", (e) => { e.preventDefault(); drop.classList.add("over"); });
drop.addEventListener("dragleave", () => drop.classList.remove("over"));
drop.addEventListener("drop", async (e) => {
  e.preventDefault();
  drop.classList.remove("over");
  const f = e.dataTransfer.files[0];
  if (f) { drop.value = await f.text(); $("filename").textContent = f.name; }
});
$("copy").addEventListener("click", async () => {
  try { await navigator.clipboard.writeText($("copy").dataset.text); $("copy").textContent = "Copied"; }
  catch { const raw = $("raw"); if (raw) { const s = getSelection(); const r = document.createRange(); r.selectNodeContents(raw); s.removeAllRanges(); s.addRange(r); } $("copy").textContent = "Selected: copy it"; }
  setTimeout(() => { $("copy").textContent = "Copy the answer"; }, 2000);
});
showOptions();
