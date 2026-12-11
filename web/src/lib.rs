//! Antza in the browser (N122): `antza_cli::run_captured` exported to JavaScript. The page's worker hands over CrysFML's
//! tables (fetched as separate files, D31) and calls `run` with the command's arguments and the files they name; the
//! answer is a JSON object {code, stdout, stderr}. Nothing leaves the page.
use wasm_bindgen::prelude::*;

/// CrysFML's table `file` (e.g. "crysfml_xray_form.tsv"), its text fetched by the page.
#[wasm_bindgen]
pub fn provide_table(file: &str, text: String) {
    antza_cli::provide_table(file, text);
}

/// The command: `args` as on the command line (a JSON array of strings), `files` the paths they name with their text
/// (a JSON object). Returns {"code": …, "stdout": …, "stderr": …}.
#[wasm_bindgen]
pub fn run(args: &str, files: &str) -> String {
    let parsed = (|| -> Result<(Vec<String>, Vec<(String, Vec<u8>)>), String> {
        let a: Vec<String> = serde_json::from_str(args).map_err(|e| format!("args: {e}"))?;
        let f: serde_json::Map<String, serde_json::Value> = serde_json::from_str(files).map_err(|e| format!("files: {e}"))?;
        let f = f.into_iter().map(|(k, v)| (k, v.as_str().unwrap_or_default().as_bytes().to_vec())).collect();
        Ok((a, f))
    })();
    let out = match parsed {
        Ok((a, f)) => antza_cli::run_captured(a, f),
        Err(e) => antza_cli::Output { code: 2, stdout: String::new(), stderr: e, written: Vec::new() },
    };
    serde_json::json!({"code": out.code, "stdout": out.stdout, "stderr": out.stderr}).to_string()
}

/// The engine's version, for the page's footer.
#[wasm_bindgen]
pub fn version() -> String {
    let out = antza_cli::run_captured(vec!["version".into()], Vec::new());
    out.stdout.trim().to_string()
}
