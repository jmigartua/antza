//! L100: `antza fcalc`, M2's structure-factor test, on two COD entries with their deposited reflections (CC0).
//! COD 2200255 (P6₃mc, the validation case): the deposited model's R1 against the measured F² must come within 0.2 %
//! of the authors' 2.23 % (it was 2.27 % when first validated, with R 0.46 % against the authors' own F²calc).
//! COD 2014963 (La₀.₈₁₅Ba₀.₁₈₅MnO₃ in I2/c, a centred cell with a mixed La/Ba site): its asymmetric unit must map onto
//! the engine's primitive atoms. Before L100 it did not: the image kept per primitive-cell atom lay a centring vector
//! away and the comparison, made in the conventional cell, found it 1.75 Å off.

use std::path::PathBuf;
use std::process::Command;

fn fcalc(id: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/cod");
    let cif = dir.join(format!("cod-{id}.cif"));
    let hkl = dir.join(format!("cod-{id}.hkl"));
    let out = Command::new(env!("CARGO_BIN_EXE_antza"))
        .args(["fcalc", "0.02", cif.to_str().unwrap(), hkl.to_str().unwrap()])
        .output()
        .expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The value of `"R1":` in the block that follows `"<model>":{`.
fn r1(card: &str, model: &str) -> f64 {
    let block = &card[card.find(&format!("\"{model}\":{{")).expect("model block")..];
    let v = &block[block.find("\"R1\":").expect("R1") + 5..];
    v[..v.find([',', '}']).unwrap()].parse().unwrap()
}

#[test]
fn deposited_model_reproduces_the_authors_r1() {
    let card = fcalc("2200255");
    let r = r1(&card, "H");
    assert!((r - 0.0223).abs() < 0.002, "R1(H) {r} against the authors' 0.0223: {card}");
}

#[test]
fn centred_cell_maps_onto_the_primitive_atoms() {
    let card = fcalc("2014963");
    let (h, g) = (r1(&card, "H"), r1(&card, "G"));
    // a displacement of 0.008 Å changes R1 by little; both models must be a real fit, not a failed mapping
    assert!(h < 0.08 && g < 0.08 && (g - h).abs() < 0.01, "R1 H {h}, G {g}: {card}");
}
