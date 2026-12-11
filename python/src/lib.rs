//! `antza._antza`: the engine's command called in process (N121). `run(args, files)` is `antza_cli::run_captured`: the
//! arguments as on the command line, `files` the paths they name with their bytes; it returns the exit code, the
//! standard output and error, and the files the command wrote. Nothing touches the disk.
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyDict};
use std::collections::BTreeMap;

#[pyfunction]
#[pyo3(signature = (args, files=None))]
fn run(py: Python<'_>, args: Vec<String>, files: Option<BTreeMap<String, Vec<u8>>>) -> PyResult<(i32, String, String, Py<PyDict>)> {
    let out = antza_cli::run_captured(args, files.unwrap_or_default().into_iter().collect());
    let written = PyDict::new(py);
    for (k, v) in out.written {
        written.set_item(k, PyBytes::new(py, &v))?;
    }
    Ok((out.code, out.stdout, out.stderr, written.unbind()))
}

/// CrysFML's tables handed over from the package's own files (D31: read at run time, never compiled in).
#[pyfunction]
fn provide_table(file: &str, text: String) {
    antza_cli::provide_table(file, text);
}

#[pymodule]
fn _antza(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(run, m)?)?;
    m.add_function(wrap_pyfunction!(provide_table, m)?)?;
    Ok(())
}
