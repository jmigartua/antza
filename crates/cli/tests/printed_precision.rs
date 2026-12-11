//! L099: special-position coordinates printed without an s.u. and rounded (0.0833 for 1/12) are read as the special
//! value they round, within half of their last printed digit. COD 2018578 (CC0), declared P6₅22 with c = 15.87 Å: read
//! as printed, images disagree by up to 0.001 Å and the symmetry search found P1; read by its printed precision, P6₅22.

use std::path::PathBuf;
use std::process::Command;

#[test]
fn rounded_special_coordinates_keep_the_declared_group() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/cod/cod-2018578.cif");
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["find", "0.001", file.to_str().unwrap()]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let card = String::from_utf8_lossy(&out.stdout);
    assert!(card.contains("\"number\":179"), "not P6_5 2 2: {card}");
}
