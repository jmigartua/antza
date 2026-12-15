//! Fixtures the public edition does not carry (N109): diff-ref-struct's files (ISODISTORT's case A, the course's
//! AMPLIMODES outputs, FullProf's tutorials, its publish examples) and the Bilbao server's pages saved by hand
//! (`ecosystem/data/oracle/bcs/`, D7, D18). A test that needs them returns early, saying so, when they are absent; with
//! `ANTZA_REQUIRE_FIXTURES` set (the private repository's `make rust`) a missing fixture fails the test instead.
#![allow(dead_code)]
use std::path::{Path, PathBuf};

fn present(root: Option<&Path>, what: &str) -> bool {
    if root.is_some_and(Path::exists) {
        return true;
    }
    if std::env::var_os("ANTZA_REQUIRE_FIXTURES").is_some() {
        match root {
            Some(r) => panic!("fixture missing: {} ({what})", r.display()),
            None => panic!("fixture missing: {what} (ANTZA_DRS is not set)"),
        }
    }
    eprintln!("skipped: {what} is not distributed with this edition");
    false
}

/// diff-ref-struct's files, read in place in the authors' copy of that repository, whose folder the environment variable
/// `ANTZA_DRS` names (the private repository's Makefile sets it); unset or absent, the tests that need them skip.
pub fn drs() -> bool {
    let root = std::env::var_os("ANTZA_DRS").map(|d| PathBuf::from(d).join("manuals"));
    present(root.as_deref(), "diff-ref-struct's reference files")
}

/// A path inside diff-ref-struct's folder; called only after `drs()` said the files are there.
pub fn drs_path(rel: &str) -> PathBuf {
    PathBuf::from(std::env::var_os("ANTZA_DRS").expect("ANTZA_DRS names diff-ref-struct's folder")).join(rel)
}

/// The Bilbao server's pages saved by hand (D7).
pub fn bcs() -> bool {
    present(Some(&PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../ecosystem/data/oracle/bcs")), "the saved Bilbao server pages")
}
