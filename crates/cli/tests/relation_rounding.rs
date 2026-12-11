//! N82, rule 2: an atom on a special position whose printed coordinates break the site's relation by rounding is
//! projected onto the site (the bound is the printed rounding, never an s.u.). Four COD entries (CC0) the engine read
//! below their declared group before the rule (L100), each now read as declared:
//! 2243276 TbAl₃(BO₃)₄ R32 (x − y = 2/3 printed 0.7418, 0.0752; read P1 before), 2300613 K₃B₆O₁₀Br R3m (x, 2x printed
//! 0.0871, 0.1741; read R3), 2209030 P6₃/mmc (x, 2x printed 0.2135, 0.4269; read P2₁/m), 2233314 P-3m1 (read P-1).

use std::path::PathBuf;
use std::process::Command;

fn found(id: &str) -> String {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../data/examples/cod/cod-{id}.cif"));
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["find", "0.001", file.to_str().unwrap()]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn a_two_fold_axis_with_a_rounded_relation() {
    let c = found("2243276");
    assert!(c.contains("\"number\":155"), "not R32: {c}");
}

#[test]
fn a_mirror_with_a_rounded_relation() {
    let c = found("2300613");
    assert!(c.contains("\"number\":160"), "not R3m: {c}");
}

#[test]
fn a_hexagonal_site_with_a_rounded_relation() {
    let c = found("2209030");
    assert!(c.contains("\"number\":194"), "not P6_3/mmc: {c}");
}

#[test]
fn a_trigonal_site_with_a_rounded_relation() {
    let c = found("2233314");
    assert!(c.contains("\"number\":164"), "not P-3m1: {c}");
}
