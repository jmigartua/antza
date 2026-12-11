//! Fixtures the public edition does not carry (N109): diff-ref-struct's files (ISODISTORT's case A, the course's
//! AMPLIMODES outputs, FullProf's tutorials, its publish examples) and the Bilbao server's pages saved by hand
//! (`ecosystem/data/oracle/bcs/`, D7, D18). A test that needs them returns early, saying so, when they are absent; with
//! `ANTZA_REQUIRE_FIXTURES` set (the private repository's `make rust`) a missing fixture fails the test instead.
#![allow(dead_code)]
use std::path::{Path, PathBuf};

fn present(root: &Path, what: &str) -> bool {
    if root.exists() {
        return true;
    }
    if std::env::var_os("ANTZA_REQUIRE_FIXTURES").is_some() {
        panic!("fixture missing: {} ({what})", root.display());
    }
    eprintln!("skipped: {what} is not distributed with this edition");
    false
}

/// diff-ref-struct's files, read in place in the authors' repository.
pub fn drs() -> bool {
    present(&PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals"), "diff-ref-struct's reference files")
}

/// The Bilbao server's pages saved by hand (D7).
pub fn bcs() -> bool {
    present(&PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../ecosystem/data/oracle/bcs"), "the saved Bilbao server pages")
}
