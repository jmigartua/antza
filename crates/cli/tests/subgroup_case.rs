//! `antza subgroup-case` (R7, N50, I13): isotropy subgroups of Fm-3m from ISOTROPY's list (the oracle record
//! `ecosystem/data/oracle/isotropy/2026-11-26/`, D18: its results only), each checked inside Fm-3m, its domain states
//! counted as cosets (as many as the index), a structure generated in it and then folded (`antza folding`, T12).
//! Four of the seventeen: I4/m (GM4+, P1), C2/c with an origin shift (GM4+ ⊕ X3+), P4₂/nnm with an origin shift
//! (X3+, P2) and C2/m in a doubled cell (GM4+ ⊕ X3+, n = 2: the parent translations that are not H's give the
//! antiphase domains).

use std::path::PathBuf;
use std::process::Command;

fn field(card: &str, key: &str) -> i64 {
    let at = card.find(&format!("\"{key}\":")).unwrap_or_else(|| panic!("{key} not in {card}")) + key.len() + 3;
    card[at..].chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().unwrap()
}

#[test]
fn isotropy_subgroups_have_their_domains_and_fold() {
    let parent = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/course/sr2scsbo6").join("input_caseA_parent_Fm-3m.cif");
    let tmp = std::env::temp_dir();
    // (type, basis, origin, n, domain states, |N|, sets)
    let cases = [
        ("87", "-1/2b-1/2c,1/2b-1/2c,a", ["0", "0", "0"], 1, 6, 32, 2),
        ("15", "c,a,b", ["0.25", "0", "0.25"], 1, 24, 0, 0),
        ("134", "a,b,c", ["0", "0", "-0.5"], 1, 12, 0, 0),
        ("12", "-a+b,a+b,-c", ["0", "0", "0"], 2, 48, 32, 4),
    ];
    for (number, basis, o, n, states, n_order, sets) in cases {
        let cif = tmp.join(format!("antza_subgroup_case_{number}.cif"));
        let out = Command::new(env!("CARGO_BIN_EXE_antza"))
            .args(["subgroup-case", parent.to_str().unwrap(), number, basis, o[0], o[1], o[2], "7", "0.01", cif.to_str().unwrap()])
            .output().expect("antza runs");
        assert!(out.status.success(), "{number}: {}", String::from_utf8_lossy(&out.stderr));
        let card = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(field(&card, "supercell"), n, "{number}");
        assert_eq!(field(&card, "domain_states"), states, "{number}");
        assert_eq!(field(&card, "G_in_supercell"), 192 * n * n * n, "{number}");
        assert_eq!(field(&card, "H_in_supercell") * states, 192 * n * n * n, "{number}: |H| · states = |G|");
        let out = Command::new(env!("CARGO_BIN_EXE_antza"))
            .args(["folding", parent.to_str().unwrap(), cif.to_str().unwrap(), basis, o[0], o[1], o[2]])
            .output().expect("antza runs");
        assert!(out.status.success(), "{number}: {}", String::from_utf8_lossy(&out.stderr));
        let fold = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(fold.contains("\"t12\":true"), "{number}: {fold}");
        assert_eq!(field(&fold, "distinct_amplitude_sets") * field(&fold, "stabiliser_order"), field(&fold, "normaliser_order"), "{number}");
        if n_order > 0 {
            assert_eq!(field(&fold, "normaliser_order"), n_order, "{number}");
            assert_eq!(field(&fold, "distinct_amplitude_sets"), sets, "{number}");
        }
    }
}
