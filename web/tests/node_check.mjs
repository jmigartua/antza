// N122 (L191): the WebAssembly build against the command line, in Node. The chain of the course's Sr₂ScSbO₆, the PSEUDO
// mode on a BaTiO₃-like structure in PSEUDO's text, and fcalc on a COD entry with its reflections (CrysFML's tables
// handed over from memory, as the page does): the same standard output as `antza`, byte for byte.
// usage: node web/tests/node_check.mjs   (ANTZA_BIN: the command to compare with)
import { readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { homedir } from "node:os";
import { fileURLToPath } from "node:url";
import path from "node:path";
import init, { run, provide_table, version } from "../site/pkg/antza_web.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "../..");
const bin = process.env.ANTZA_BIN || path.join(homedir(), ".cargo/target/release/antza");
await init({ module_or_path: readFileSync(path.join(here, "../site/pkg/antza_web_bg.wasm")) });
for (const t of ["crysfml_xray_form.tsv", "crysfml_anomalous.tsv", "crysfml_neutron_b.tsv", "crysfml_anodes.tsv", "crysfml_fullprof_symbols.tsv"]) {
  provide_table(t, readFileSync(path.join(root, "data/lgpl", t), "utf8"));
}
const bcs = "99\n4.0 4.0 4.05 90 90 90\n4\nBa 1 1a 0 0 0\nTi 2 1b 0.5 0.5 0.45\nO 3 1b 0.5 0.5 0.02\nO 4 2c 0.5 0 0.53\n";
const course = path.join(root, "data/examples/course/sr2scsbo6/input_caseA_distorted_P21n.cif");
const cif = path.join(root, "data/examples/cod/cod-2200255.cif"), hkl = path.join(root, "data/examples/cod/cod-2200255.hkl");
import { writeFileSync, mkdtempSync } from "node:fs";
const tmp = mkdtempSync(path.join(process.env.TMPDIR || "/tmp", "antza-web-"));
writeFileSync(path.join(tmp, "s.bcs"), bcs);
const cases = [
  { name: "chain", args: ["chain", "0.02", "1.0", course, "4"], files: { [course]: readFileSync(course, "utf8") } },
  { name: "pseudo (text)", args: ["pseudo", path.join(tmp, "s.bcs"), "2"], files: { [path.join(tmp, "s.bcs")]: bcs } },
  { name: "pseudo (json)", args: ["pseudo", path.join(tmp, "s.bcs"), "2", "--json"], files: { [path.join(tmp, "s.bcs")]: bcs } },
  { name: "fcalc", args: ["fcalc", "0.02", cif, hkl, "4"], files: { [cif]: readFileSync(cif, "utf8"), [hkl]: readFileSync(hkl, "utf8") } },
];
let failed = 0;
for (const c of cases) {
  const w = JSON.parse(run(JSON.stringify(c.args), JSON.stringify(c.files)));
  const n = spawnSync(bin, c.args, { encoding: "utf8" });
  const same = w.code === n.status && w.stdout === n.stdout;
  if (!same) failed++;
  console.log(`${same ? "same" : "DIFFERENT"}: ${c.name} (${w.stdout.length} characters${same ? "" : `; wasm code ${w.code} ${w.stderr.slice(0, 200)}`})`);
}
console.log(`engine ${version()}; ${cases.length - failed} of ${cases.length} identical to the command line`);
process.exit(failed ? 1 : 0);
