//! `antza folding` (R7, N50): the equivalent amplitude sets of Sr₂ScSbO₆ in P2₁/n (diff-ref-struct's ISODISTORT case A)
//! under the normaliser of P2₁/n in Fm-3m. The normaliser has 16 elements modulo the distorted lattice, four cosets of
//! H; the four amplitude sets are distinct, the two tilt modes (GM+[3]a, ISODISTORT's GM4+, and k(0,1,0)+[3]a) taking
//! both signs, so the stabiliser is H itself and k · |S| = |N| (T12: 4 · 4 = 16). Each irrep's amplitude (the norm of
//! its modes' amplitudes) is the same in every set, as it must be.
mod common;

use std::path::PathBuf;
use std::process::Command;

#[test]
fn sr2scsbo6_has_four_equivalent_amplitude_sets_and_t12_holds() {
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/course/sr2scsbo6");
    let out = Command::new(env!("CARGO_BIN_EXE_antza"))
        .args(["folding", d.join("input_caseA_parent_Fm-3m.cif").to_str().unwrap(), d.join("input_caseA_distorted_P21n.cif").to_str().unwrap(), "1/2a+1/2b,-1/2a+1/2b,c"])
        .output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let card = String::from_utf8_lossy(&out.stdout).into_owned();
    for want in ["\"normaliser_order\":16", "\"cosets_of_H_in_N\":4", "\"distinct_amplitude_sets\":4", "\"stabiliser_order\":4", "\"t12\":true"] {
        assert!(card.contains(want), "{want} not in {card}");
    }
    // the sets: equal absolute values mode by mode (sign changes only), the tilts' signs all four ways
    let sets: Vec<Vec<f64>> = card.split("\"sets\":[").nth(1).unwrap().split("],\n\"certificates\"").next().unwrap()
        .lines().filter(|l| l.starts_with('[')).map(|l| l.trim_end_matches(',').trim_matches(|c| c == '[' || c == ']').split(',').map(|x| x.parse().unwrap()).collect()).collect();
    assert_eq!(sets.len(), 4);
    for s in &sets {
        assert_eq!(s.len(), sets[0].len());
        assert!(s.iter().zip(&sets[0]).all(|(a, b)| (a.abs() - b.abs()).abs() < 1e-6));
    }
    let mut signs: Vec<(bool, bool)> = sets.iter().map(|s| (s[2] > 0.0, s[7] > 0.0)).collect();
    signs.sort();
    signs.dedup();
    assert_eq!(signs.len(), 4);
}

/// The other subgroups among the AMPLIMODES analyses of the course (diff-ref-struct's files): Sr₂ScSbO₆ at 450 K in
/// I2/m (|N| 16, two cosets, two sets) and at 600 K in I4/m (|N| 32, two cosets, two sets), the stabiliser H each time.
#[test]
fn i2m_and_i4m_fold_into_two_sets_each() {
    if !common::drs() {
        return;
    }
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals/bcs/mode-crystallography-manual/course-um6p-2024/04_tools_materials");
    for (file, h, n, sets, s) in [("0_2_MonoclinicToCubicTransData.txt", 12, 16, 2, 8), ("0_3_TetragonalToCubicTrans2.txt", 87, 32, 2, 16)] {
        let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["folding", "--amplimodes", d.join(file).to_str().unwrap(), "1"]).output().expect("antza runs");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let card = String::from_utf8_lossy(&out.stdout).into_owned();
        for want in [format!("\"H\":{{\"number\":{h},"), format!("\"normaliser_order\":{n}"), format!("\"distinct_amplitude_sets\":{sets}"), format!("\"stabiliser_order\":{s}"), "\"t12\":true".to_string()] {
            assert!(card.contains(&want), "{file}: {want} not in {card}");
        }
    }
}
