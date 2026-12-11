//! `antza supergroups-of` on a structure whose origin is off the grid of seventy-seconds (N47): its origin is moved to
//! a special position of its group, the move verified and reported, and the search goes on, as the chain does since
//! N37. The fixture is COD 8103887 (P3₁21) expanded to the whole cell and moved by (0.0123, 0.0071, 0.0049), written
//! in P 1 (`cod-8103887-offgrid.cif`, the COD's terms in its header): the same structure, so its candidates must be
//! those of the original file. A threefold axis is needed: with diagonal rotations only (orthorhombic, monoclinic) the
//! rounded operators of a shifted structure always close and only drift: that case is N48's, tested below on bassanite
//! (COD 9017457 moved the same way, `cod-9017457-offgrid.cif`).

use std::path::PathBuf;
use std::process::Command;

fn fixture(name: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(name).to_string_lossy().into_owned()
}

fn supergroups_of(name: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["supergroups-of", "0.02", &fixture(name), "4"]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Each candidate's type, kind and index, sorted: what must not depend on the origin.
fn candidates(out: &str) -> Vec<String> {
    let block = out.split("\"candidates\":[").nth(1).and_then(|r| r.split("],\n\"certificates\"").next()).unwrap_or("");
    let field = |row: &str, key: &str| row.split(&format!("\"{key}\":")).nth(1).map(|r| r.split(',').next().unwrap().to_string()).unwrap_or_default();
    let mut v: Vec<String> = block.lines().filter(|l| l.starts_with('{'))
        .map(|row| format!("{} {} {} {}", field(row, "number"), field(row, "kind"), field(row, "index"), field(row, "consistent"))).collect();
    v.sort();
    v
}

#[test]
fn an_off_grid_origin_is_moved_and_the_candidates_are_the_original_ones() {
    let moved = supergroups_of("cod-8103887-offgrid.cif");
    let check: f64 = moved.split("\"origin_moved\":{").nth(1).and_then(|r| r.split("\"check\":").nth(1))
        .and_then(|r| r.split(',').next()).and_then(|x| x.parse().ok()).expect("the move is reported with its check");
    // a CIF's few digits: the moved structure is kept within the tolerance its group was found with, as `origin_to_grid`
    // requires (averaged structures in a chain are kept to 1e-14 Å, chain_origin.rs)
    assert!(check <= 1e-3, "check {check}");
    let original = supergroups_of("cod-8103887.cif");
    assert!(original.contains("\"origin_moved\":null"), "the original's origin is on the grid");
    let (a, b) = (candidates(&moved), candidates(&original));
    assert!(!a.is_empty());
    assert_eq!(a, b);
}

/// Each candidate's type, kind, index and displacements, sorted: the numbers that drifted before N48.
fn numbers(out: &str) -> Vec<String> {
    let block = out.split("\"candidates\":[").nth(1).and_then(|r| r.split("],\n\"certificates\"").next()).unwrap_or("");
    let field = |row: &str, key: &str| row.split(&format!("\"{key}\":")).nth(1).map(|r| r.split(',').next().unwrap().to_string()).unwrap_or_default();
    let mut v: Vec<String> = block.lines().filter(|l| l.starts_with('{'))
        .map(|row| ["number", "kind", "index", "max_displacement", "mean_displacement"].map(|k| field(row, k)).join(" ")).collect();
    v.sort();
    v
}

#[test]
fn an_off_grid_origin_whose_operators_still_close_is_moved_and_nothing_drifts() {
    // N48: bassanite (COD 9017457, B 1 1 2) expanded to P 1 and moved by (0.0123, 0.0071, 0): a twofold axis alone, so
    // the rounded operators close anyway; before N48 its nearest candidate read 0.3374 Å against the original's 0.3352
    let moved = supergroups_of("cod-9017457-offgrid.cif");
    let before: f64 = moved.split("\"off_grid_before\":").nth(1).and_then(|r| r.split('}').next()).and_then(|x| x.parse().ok())
        .expect("the move is reported with how far off the grid the operators were");
    assert!(before > 1e-4, "{before}");
    let original = supergroups_of("cod-9017457.cif");
    assert!(original.contains("\"origin_moved\":null"));
    let (a, b) = (numbers(&moved), numbers(&original));
    assert!(a.iter().any(|r| r.contains("0.3352")), "{a:?}");
    assert_eq!(a, b);
}
