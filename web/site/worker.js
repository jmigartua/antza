// Antza's engine in a worker (N122): the WebAssembly build of the command, CrysFML's tables fetched as separate files
// and handed over before the first call (D31), then one message per run: {id, args, files} → {id, code, stdout, stderr}.
import init, { run, provide_table, version } from "./pkg/antza_web.js";

const TABLES = ["crysfml_xray_form.tsv", "crysfml_anomalous.tsv", "crysfml_neutron_b.tsv", "crysfml_anodes.tsv", "crysfml_fullprof_symbols.tsv"];

const ready = (async () => {
  await init();
  for (const t of TABLES) {
    const r = await fetch(`lgpl/${t}`);
    if (!r.ok) throw new Error(`lgpl/${t}: ${r.status}`);
    provide_table(t, await r.text());
  }
  return JSON.parse(version()).engine;
})();

ready.then((v) => postMessage({ ready: true, version: v }), (e) => postMessage({ ready: false, error: String(e) }));

onmessage = async (e) => {
  const { id, args, files } = e.data;
  try {
    await ready;
    const t0 = performance.now();
    const r = JSON.parse(run(JSON.stringify(args), JSON.stringify(files)));
    postMessage({ id, ...r, ms: performance.now() - t0 });
  } catch (err) {
    postMessage({ id, code: 101, stdout: "", stderr: `the engine stopped: ${err}` });
  }
};
