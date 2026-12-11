//! R7 (N52, D21): irrep labels computed from characters, and the folding on many amplitude sets (N50, G7).
//!
//! The labels: every irrep of the course's AMPLIMODES analyses (Fm-3m parents) that AMPLIMODES names, by its modes or
//! by its summary's amplitude, gets the same name from Antza's characters (GM1+, GM3+, GM4+, GM5+, X2+, X3+, X5+);
//! none differs. Generated structures in isotropy subgroups show their order parameter's irrep (GM4+ for I4/m, X3+
//! for P4₂/nnm with its origin shift).
//!
//! The folding sets: on Sr₂ScSbO₆ in P2₁/n, N's matrices reproduce diff-ref-struct's decomposition in every moved
//! frame, and T12 holds on 2 000 random amplitude sets drawn in fixed spaces of random subgroups.
mod common;

use std::path::PathBuf;
use std::process::Command;

fn field(card: &str, key: &str) -> f64 {
    let at = card.find(&format!("\"{key}\":")).unwrap_or_else(|| panic!("{key} not in {card}")) + key.len() + 3;
    card[at..].chars().take_while(|c| c.is_ascii_digit() || ".-e+".contains(*c)).collect::<String>().parse().unwrap()
}

fn course() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals/bcs/mode-crystallography-manual/course-um6p-2024/04_tools_materials")
}

#[test]
fn labels_equal_amplimodes_names() {
    if !common::drs() {
        return;
    }
    let files: Vec<String> = ["0_1_P21nToCubicTransData.txt", "0_2_MonoclinicToCubicTransData.txt", "0_3_TetragonalToCubicTrans2.txt", "0_4_co_te_data_012.txt"]
        .iter().map(|f| course().join(f).to_str().unwrap().to_string()).collect();
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).arg("labels-amplimodes").args(&files).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let card = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(field(&card, "differ"), 0.0, "{card}");
    assert!(field(&card, "agree") >= 54.0, "{card}");
    assert!(!card.contains("\"error\""), "{card}");
}

#[test]
fn isotropy_structures_show_their_order_parameter() {
    if !common::drs() {
        return;
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let parent = root.join("../../20261001/20261009_diff-ref-str/manuals/bcs/isodistort/input_caseA_parent_Fm-3m.cif");
    for (cif, basis, o, want) in [("GM4p_87_P1.cif", "-1/2b-1/2c,1/2b-1/2c,a", ["0", "0", "0"], "GM4+"), ("X3p_134_P2.cif", "a,b,c", ["0", "0", "-0.5"], "X3+")] {
        let out = Command::new(env!("CARGO_BIN_EXE_antza"))
            .args(["modes", parent.to_str().unwrap(), root.join("data/isotropy").join(cif).to_str().unwrap(), basis, o[0], o[1], o[2]])
            .output().expect("antza runs");
        assert!(out.status.success(), "{cif}: {}", String::from_utf8_lossy(&out.stderr));
        let card = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(card.contains(&format!("\"label\":\"{want}\"")), "{cif}: {want} not in {card}");
        assert!(!card.contains("\"label\":null"), "{cif}: an irrep without a label in {card}");
    }
}

#[test]
fn folding_sets_agree_with_the_decomposition_and_t12() {
    if !common::drs() {
        return;
    }
    let out = Command::new(env!("CARGO_BIN_EXE_antza"))
        .args(["folding-sets", "--amplimodes", course().join("0_1_P21nToCubicTransData.txt").to_str().unwrap(), "1", "2000", "7"])
        .output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let card = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(field(&card, "normaliser_order"), 16.0);
    assert_eq!(field(&card, "failures"), 0.0, "{card}");
    assert!(field(&card, "decomposition") < 1e-9, "{card}");
    assert!(field(&card, "products") < 1e-9 && field(&card, "orthogonality") < 1e-9, "{card}");
    assert!(field(&card, "stabilisers") >= 3.0, "{card}");
}

/// L076: the tilts axis by axis. P4/mnc (X3+ alone) is a single in-phase tilt (Glazer a0a0c+ up to the axes), and
/// P4/m (GM4+ and X3+ coupled, a row Howard, Kennedy and Woodward removed) tilts both ways about one axis.
#[test]
fn tilts_reproduce_glazer_and_the_removed_rows() {
    if !common::drs() {
        return;
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let parent = root.join("../../20261001/20261009_diff-ref-str/manuals/bcs/isodistort/input_caseA_parent_Fm-3m.cif");
    for (cif, basis, o, glazer, same) in [("X3p_128_P1.cif", "1/2a-1/2c,1/2a+1/2c,-b", ["0", "0", "0"], "a0b+a0", false),
                                           ("GM4p_X3p_83_P11P12.cif", "-1/2b+1/2c,1/2b+1/2c,-a", ["0", "0", "0"], "a±b0b0", true)] {
        let out = Command::new(env!("CARGO_BIN_EXE_antza"))
            .args(["tilts", parent.to_str().unwrap(), root.join("data/isotropy").join(cif).to_str().unwrap(), basis, o[0], o[1], o[2]])
            .output().expect("antza runs");
        assert!(out.status.success(), "{cif}: {}", String::from_utf8_lossy(&out.stderr));
        let card = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(card.contains(&format!("\"glazer\":\"{glazer}\"")), "{cif}: {card}");
        assert!(card.contains(&format!("\"same_axis\":{same}")), "{cif}: {card}");
    }
}
