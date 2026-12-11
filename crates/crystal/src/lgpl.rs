//! CrysFML's tables (J. Rodríguez-Carvajal, ILL; LGPL-3), kept as tab-separated files under `data/lgpl/` and read at
//! run time (D31): each file holds the entries of one table of diff-ref-struct's generated Rust source, literal for
//! literal, so that every number parses to the f64 the compiler made of the same text.
//!
//! Where the files are looked for, in order: `$ANTZA_DATA/lgpl/`; beside the executable (`data/lgpl/`,
//! `../data/lgpl/`, `../share/antza/data/lgpl/`); the source tree this crate was built from.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::Mutex;

/// Tables handed over from memory (`provide`), looked up before any file: the browser page and the Python package.
static PROVIDED: Mutex<BTreeMap<String, &'static str>> = Mutex::new(BTreeMap::new());

/// A table's text given from memory, under its file's name (e.g. "crysfml_xray_form.tsv"); call before the first use.
pub fn provide(file: &str, text: String) {
    PROVIDED.lock().unwrap().insert(file.to_string(), Box::leak(text.into_boxed_str()));
}

fn candidates(file: &str) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(d) = std::env::var_os("ANTZA_DATA") {
        dirs.push(PathBuf::from(d));
    }
    if let Some(exe) = std::env::current_exe().ok().and_then(|e| e.parent().map(PathBuf::from)) {
        dirs.push(exe.join("data"));
        dirs.push(exe.join("../data"));
        dirs.push(exe.join("../share/antza/data"));
    }
    dirs.push(PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../data")));
    dirs.into_iter().map(|d| d.join("lgpl").join(file)).collect()
}

/// The rows of `file` (the header skipped), each with exactly `columns` fields. The text is kept for the life of the
/// program, so that the fields are `&'static str` as in the generated tables. A missing or malformed file stops the
/// program with its name: these tables have no fallback.
pub(crate) fn rows(file: &str, columns: usize) -> Vec<Vec<&'static str>> {
    let provided = PROVIDED.lock().unwrap().get(file).copied();
    let (path, text) = match provided {
        Some(t) => (PathBuf::from(format!("(provided) {file}")), t),
        None => {
            let tried = candidates(file);
            let Some((path, text)) = tried.iter().find_map(|p| std::fs::read_to_string(p).ok().map(|t| (p.clone(), t))) else {
                panic!("antza: CrysFML's table {file} not found (set ANTZA_DATA to the folder holding lgpl/); looked in {tried:?}");
            };
            (path, &*Box::leak(text.into_boxed_str()))
        }
    };
    let mut lines = text.lines();
    let header = lines.next().unwrap_or("");
    assert_eq!(header.split('\t').count(), columns, "{}: header has not {columns} columns", path.display());
    lines
        .enumerate()
        .map(|(i, l)| {
            let f: Vec<&'static str> = l.split('\t').collect();
            assert_eq!(f.len(), columns, "{} line {}: {} fields for {columns}", path.display(), i + 2, f.len());
            f
        })
        .collect()
}

/// A number of a table, as the compiler would read the literal.
pub(crate) fn num<T: std::str::FromStr>(file: &str, s: &str) -> T {
    s.parse().unwrap_or_else(|_| panic!("antza: {file}: «{s}» is not a number"))
}
