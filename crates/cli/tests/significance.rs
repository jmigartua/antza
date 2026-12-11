//! N73: G1 by the GUM (`antza significance`), on COD entries (CC0, S32) and one of diff-ref-struct's refined files.
//! KNN (COD 1563471, P4mm, its nearest consistent supergroup P4/mmm at 0.061 Å): significant. YBa₂Cu₃O₇₋δ (COD 2105795,
//! Pmmm → P4/mmm at 0.001 Å): consistent with G, as the data tests found it (L100). La₂CoMnO₆ at 300 K (no s.u.'s on its
//! free coordinates): not testable. And the calibration: the structure symmetrised to G, its parameters drawn from their
//! own uncertainties, the whole search rerun on each draw; the fraction above the χ²_ν critical value must be α within
//! its binomial error (bounds fixed before the run: 3.3 standard deviations). On the polar COD 2200255 (P6₃mc) the first
//! version was conservative (40 of 2 000 above the 5 % value): the cell's columns had entered the null test.

use std::path::PathBuf;
use std::process::Command;

fn card(file: &str, extra: &[&str]) -> String {
    let f = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples").join(file);
    let mut args = vec!["significance", "0.02", f.to_str().unwrap()];
    args.extend_from_slice(extra);
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(&args).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn field<'a>(card: &'a str, key: &str) -> &'a str {
    let v = &card[card.find(&format!("\"{key}\":")).unwrap_or_else(|| panic!("{key} in {card}")) + key.len() + 3..];
    v[..v.find([',', '}']).unwrap()].trim_matches('"')
}

fn count(card: &str, key: &str) -> usize {
    field(card, key).parse().unwrap()
}

#[test]
fn a_real_distortion_is_significant() {
    let c = card("cod/cod-1563471.cif", &[]);
    assert_eq!(field(&c, "class"), "significant", "{c}");
    assert_eq!(field(&c, "nu"), "4", "{c}");
}

#[test]
fn a_distortion_within_the_uncertainties_is_consistent() {
    // KMg₁/₃Nb₂/₃OPO₄ (COD 2225167), P4₁ → P4₁22 at 0.0066(57) Å, consistent on every part (YBa₂Cu₃O₇₋δ, the first
    // fixture here, is consistent on positions only: see below)
    let c = card("cod/cod-2225167.cif", &[]);
    assert_eq!(field(&c, "class"), "consistent with G", "{c}");
}

#[test]
fn free_coordinates_without_uncertainty_are_not_testable() {
    let c = card("la2comno6/la2comno6_300K_P21n.cif", &[]);
    assert_eq!(field(&c, "class"), "not testable", "{c}");
    assert!(c.contains("\"not_testable_because\":[\""), "{c}");
}

#[test]
fn the_test_holds_its_level_under_the_null() {
    // 1 000 draws: at 5 % expect 50 (sd 6.9), at 1 % expect 10 (sd 3.1)
    let c = card("cod/cod-1563471.cif", &["--calibrate", "1000", "11"]);
    let (a5, a1) = (count(&c, "above_crit_0.05"), count(&c, "above_crit_0.01"));
    assert!((27..=73).contains(&a5) && a1 <= 20, "5 %: {a5}, 1 %: {a1}: {c}");
}

#[test]
fn the_test_holds_its_level_on_a_polar_structure() {
    // 600 draws: at 5 % expect 30 (sd 5.3), at 1 % expect 6 (sd 2.4)
    let c = card("cod/cod-2200255.cif", &["--calibrate", "600", "17"]);
    let (a5, a1) = (count(&c, "above_crit_0.05"), count(&c, "above_crit_0.01"));
    assert!((13..=47).contains(&a5) && a1 <= 14, "5 %: {a5}, 1 %: {a1}: {c}");
}

#[test]
fn the_polar_origin_is_a_convention_not_a_missing_uncertainty() {
    // COD 2104451, Cmc2₁: Mg z = 0 printed without an s.u. fixes the origin along c; COD 2103917, P-42₁m (not polar):
    // Ta5 z and Ta6 z printed without s.u.'s are missing uncertainties
    let c = card("cod/cod-2104451.cif", &[]);
    assert_eq!(field(&c, "class_positions"), "significant", "{c}");
    assert!(c.contains("\"origin_fixed\":[\"Mg z\"]"), "{c}");
    let c = card("cod/cod-2103917.cif", &[]);
    assert_eq!(field(&c, "class"), "not testable", "{c}");
    assert!(c.contains("\"origin_fixed\":[]"), "{c}");
}

#[test]
fn the_test_holds_its_level_with_a_fixed_polar_origin() {
    // 1 000 draws on COD 2104451: at 5 % expect 50 (sd 6.9)
    let c = card("cod/cod-2104451.cif", &["--calibrate", "1000", "23"]);
    let (a5, a1) = (count(&c, "above_crit_0.05"), count(&c, "above_crit_0.01"));
    assert!((27..=73).contains(&a5) && a1 <= 20, "5 %: {a5}, 1 %: {a1}: {c}");
}

#[test]
fn unrefined_coordinates_are_left_out_not_weighed_by_their_rounding() {
    // COD 2108194 (R-3): hydrogens placed by geometry, printed to six decimals without s.u.'s. Weighed by their rounding
    // (3·10⁻⁷) they made 0.008 Å «significant»; they are left out, and the refined atoms are consistent with G
    let c = card("cod/cod-2108194.cif", &[]);
    assert_eq!(field(&c, "class"), "consistent with G", "{c}");
    assert!(c.contains("\"left_out\":[\"H2\",\"H4\"]"), "{c}");
}

#[test]
fn hydrogens_left_out_of_a_polar_structure_move_nothing_the_test_sees() {
    // COD 2241193 (polar): four hydrogens placed by geometry are left out; they touched the refined atoms only through the
    // uniform shift along the polar axis, the origin's choice, which is projected out; no hydrogen is taken for the
    // origin's coordinate (calibrated at its level: 12 and 47 above the 1 % and 5 % values in 1 000 draws)
    let c = card("cod/cod-2241193.cif", &[]);
    assert_eq!(field(&c, "class_positions"), "significant", "{c}");
    assert!(c.contains("\"origin_fixed\":[]") && c.contains("\"not_testable_because\":[]"), "{c}");
}

#[test]
fn a_symmetry_broken_by_occupancy_and_metric_is_not_consistent() {
    // N87: YBa₂Cu₃O₇₋δ (COD 2105795) is consistent with P4/mmm on positions only; its chain oxygens (0.65(2) against
    // 0.16) and its cell (b − a = 0.0355 Å at about 120 s.u.) break the 4-fold
    let c = card("cod/cod-2105795.cif", &[]);
    assert_eq!(field(&c, "class_positions"), "consistent with G", "{c}");
    // the chain oxygen O5 is printed 0.16 without an s.u. (likely derived from a constraint): its occupancy is unknown,
    // not exact, so the occupancy part cannot judge it; the cell and the displacement parameters break the 4-fold
    // (Ba: U₁₁ 0.01263(19) against U₂₂ 0.01116(19))
    assert!(c.contains("\"class\":\"significant (metric, adp)\""), "{c}");
}

#[test]
fn a_metric_that_h_already_fixes_adds_no_degree_of_freedom() {
    // KMg₁/₃Nb₂/₃OPO₄ (COD 2225167): tetragonal in P4₁ and in P4₁22; a step on a alone must not break H's a = b
    let c = card("cod/cod-2225167.cif", &[]);
    let m = &c[c.find("\"metric\":").unwrap()..];
    assert!(m.starts_with("\"metric\":{\"applies\":true,\"T2\":0.000000,\"nu\":0"), "{m}");
    assert_eq!(field(&c, "class"), "consistent with G", "{c}");
}

#[test]
fn the_metric_and_occupancy_parts_hold_their_level() {
    // 2 000 draws: the cell of COD 2105795 (metric ν = 1) and the split potassium of COD 2225167 (occupancy ν = 2); at 5 %
    // expect 100 (sd 9.7)
    let m = count(&card("cod/cod-2105795.cif", &["--calibrate", "2000", "43"]), "metric_above_crit_0.05");
    let o = count(&card("cod/cod-2225167.cif", &["--calibrate", "2000", "43"]), "occupancy_above_crit_0.05");
    assert!((68..=132).contains(&m) && (68..=132).contains(&o), "metric {m}, occupancy {o}");
}


#[test]
fn every_part_agrees_for_the_revived_assignment() {
    // KMg₁/₃Nb₂/₃OPO₄ (COD 2225167) in P4₁22: positions, metric, the split potassium's occupancies (four groups the 2-fold
    // relates, equal within their s.u.'s) and the displacement parameters (ν = 30) all consistent
    let c = card("cod/cod-2225167.cif", &[]);
    assert_eq!(field(&c, "class"), "consistent with G", "{c}");
    assert!(c.contains("\"groups\":4"), "{c}");
}

#[test]
fn a_tensor_relation_broken_by_printing_is_not_an_exact_deviation() {
    // COD 2200255: Ba1 on a 3-fold axis printed U₁₁ 0.0142, U₁₂ 0.00711 (U₁₂ = U₁₁/2 exactly in the refinement); the
    // tensors are rebuilt from their free components, so no exact part remains
    let c = card("cod/cod-2200255.cif", &[]);
    assert!(c.contains("\"class\":\"significant (positions, adp)\""), "{c}");
}

#[test]
fn the_displacement_parameter_part_holds_its_level() {
    // 2 000 draws of the tensors of COD 2105795 (ν = 11): at 5 % expect 100 (sd 9.7)
    let c = card("cod/cod-2105795.cif", &["--calibrate", "2000", "53"]);
    let a = count(&c, "adp_above_crit_0.05");
    assert!((68..=132).contains(&a), "adp {a}: {c}");
}

#[test]
fn a_strained_cell_does_not_move_the_tensors() {
    // COD 4327609 (P4₂/n): in its pseudo-symmetric cell, carrying an isotropic Te by the supergroup's rotations moved it
    // by the strain (an «exact» deviation); the tensors are read with the G-symmetrised metric (the metric part tests the
    // strain), so the displacement-parameter part has no exact part and holds its level
    let c = card("cod/cod-4327609.cif", &["--calibrate", "1000", "59"]);
    let adp = &c[c.find("\"adp\":{").unwrap()..];
    assert!(adp.contains("\"exact\":false"), "{adp}");
    let a = count(&c, "adp_above_crit_0.05");
    assert!((27..=73).contains(&a), "adp {a}: {c}");
}
