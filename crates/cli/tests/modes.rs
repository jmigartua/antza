//! `antza modes` (R7, N51): the symmetry-mode decomposition through diff-ref-struct's own (read only, D3), compared with
//! ISODISTORT's printed amplitudes for Sr₂ScSbO₆ (diff-ref-struct's case A: the parent Fm-3m, the distorted P2₁/n, the
//! basis 1/2a+1/2b, -1/2a+1/2b, c), irrep by irrep and orbit by orbit, within diff-ref-struct's own tolerance for the
//! same comparison (`core/tests/isodistort.rs`: 5·10⁻⁶ √n + 2·10⁻⁶ Å, the print's five decimals).
mod common;

use std::path::PathBuf;
use std::process::Command;

fn iso_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals/bcs/isodistort")
}

#[test]
fn sr2scsbo6_amplitudes_equal_isodistort_s() {
    if !common::drs() {
        return;
    }
    let d = iso_dir();
    let out = Command::new(env!("CARGO_BIN_EXE_antza"))
        .args(["modes", d.join("input_caseA_parent_Fm-3m.cif").to_str().unwrap(), d.join("input_caseA_distorted_P21n.cif").to_str().unwrap(), "1/2a+1/2b,-1/2a+1/2b,c"])
        .output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let card = String::from_utf8_lossy(&out.stdout).into_owned();
    // the card's irreps: (is Γ, number of modes, amplitude)
    let mut ours: Vec<(bool, usize, f64, String)> = Vec::new();
    for row in card.lines().filter(|l| l.starts_with("{\"name\"")) {
        let field = |k: &str| row.split(&format!("\"{k}\":")).nth(1).unwrap().split([',', '}']).next().unwrap().to_string();
        let gamma = row.contains("\"star\":[[0.000000,0.000000,0.000000]]");
        ours.push((gamma, field("modes").parse().unwrap(), field("amplitude").parse().unwrap(), field("name")));
    }
    assert_eq!((ours.len(), ours.iter().map(|o| o.1).sum::<usize>()), (7, 12), "{card}");
    let iso = drs::isodistort::isodistort_cif(&std::fs::read_to_string(d.join("caseA_Sr2ScSbO6_P21n_modes.cif")).unwrap()).unwrap();
    let mut used = vec![false; ours.len()];
    for (key, idx) in iso.irreps() {
        let modes: Vec<&drs::isodistort::IsoMode> = idx.iter().map(|&i| &iso.modes[i]).collect();
        let amp = modes.iter().map(|m| m.value * m.value).sum::<f64>().sqrt();
        let gamma = modes[0].k == "[0,0,0]";
        let (j, o) = ours.iter().enumerate().filter(|(j, o)| !used[*j] && o.0 == gamma && o.1 == modes.len())
            .min_by(|a, b| (a.1 .2 - amp).abs().total_cmp(&(b.1 .2 - amp).abs()))
            .unwrap_or_else(|| panic!("{key}: no irrep of the card with {} modes", modes.len()));
        used[j] = true;
        let tol = 5e-6 * (modes.len() as f64).sqrt() + 2e-6;
        assert!((o.2 - amp).abs() <= tol, "{key}: {} {} against ISODISTORT's {amp}", o.3, o.2);
    }
}
